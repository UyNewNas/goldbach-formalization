from fractions import Fraction as F
a,h,Lambda=F(417,5000),F(19,125),F(153,256)
lo=(F(1,2)-3*h/2)/a
hi=F(21,4)
assert (Lambda-2*a)/a < hi
def lower_log(y):
    z=(y-1)/(y+1)
    return 2*sum((z**(2*j+1)/F(2*j+1) for j in range(8)), F(0))
margin_lo=lower_log(lo-1)-lo/4
margin_hi=lower_log(hi-1)-hi/4
logmass=lower_log(h/a)-F(3,5)
assert min(margin_lo,margin_hi,logmass)>0
floor=F(9,25)/(2*a)
assert floor==F(300,139)
Q4=F(3380883,500000)*F(1791104291,6225985080)
B=F(5271085630451777928719348359171257541801824013,2742952509978644604793778369418231808000000000)
Th=F(5900940623085383187303,2**80)
L5s=F(1435297520488717065538013,604462909807314587353088)
cheap=B+(F(3,32)+Th)/4
modified=cheap-(L5s-floor)/4
gap=Q4-modified
debit_threshold=L5s-4*(cheap-Q4)
assert gap>0
for k,v in dict(s_lo=lo,s_hi=hi,endpoint_margin_lo=margin_lo,endpoint_margin_hi=margin_hi,logmass_margin=logmass,ordinary_scalar_floor=floor,cheap_modified=modified,deficit_to_Q4=gap,L5_only_required_floor=debit_threshold).items():
    print(f"{k}={v}")
    print(f"{k}_decimal_display={float(v):.15f}")

T,theta=F(153,256),F(7,32)
W=T-3*a/8
u1=(2-(2+2*theta)*W)/(3-4*theta)
u2=(2-2*W-theta)/3
v0=2*W-1
g={
"full_squares_margin":F(1,2)-3*h,
"W_alpha_margin":F(1,2)+a-W,
"W_second_initial_margin":1-T-2*h,
"W_first_capacity_reserve":u1-v0-a,
"W_second_capacity_at_boundary":u2-v0-a,
"strip_unit_power_margin":F(1,2)-2*h-a,
"first_rough_lower_square_margin":F(1,2)-3*h/2-2*a,
"small_rank_t1_license_margin":F(57,224)-h,
}
for k,v in g.items(): print(f'{k}={v}')
assert g['W_second_capacity_at_boundary']==0
assert all(v>0 for k,v in g.items() if k!='W_second_capacity_at_boundary')
