import ImbalancedChen.F096ActualParentFamily
import Mathlib.Tactic

namespace ImbalancedChen.F096ActualParentProjection

open ImbalancedChen.F096ParentProjectionKeys
open ImbalancedChen.Certificates.PairedV2.FullMask

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

abbrev aQ : ℚ := ImbalancedChen.Certificates.PairedV2.a
abbrev hQ : ℚ := ImbalancedChen.Certificates.PairedV2.h
abbrev dQ : ℚ := ImbalancedChen.Certificates.PairedV2.d
abbrev muQ : ℚ := ImbalancedChen.Certificates.PairedV2.mu

def fineTLower (i : ℕ) : ℚ := muQ + (dQ-muQ)*i/512
def fineTUpper (i : ℕ) : ℚ := muQ + (dQ-muQ)*(i+1)/512
def fineULower (j : ℕ) : ℚ := aQ + (hQ-aQ)*j/512
def fineUUpper (j : ℕ) : ℚ := aQ + (hQ-aQ)*(j+1)/512

def coarseTLower (i : Bin) : ℚ := 19/125 + (59/250-19/125)*i.val/48
def coarseTUpper (i : Bin) : ℚ := 19/125 + (59/250-19/125)*(i.val+1)/48
def coarseULower (i : Bin) : ℚ := 417/5000 + (19/125-417/5000)*i.val/48
def coarseUUpper (i : Bin) : ℚ := 417/5000 + (19/125-417/5000)*(i.val+1)/48

def tOverlapList : Fin 512 → List Bin :=
  ![
    [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin), (25 : Bin)], [(25 : Bin)], [(25 : Bin)],
    [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)],
    [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)],
    [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin), (26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)],
    [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)],
    [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)],
    [(26 : Bin)], [(26 : Bin), (27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)],
    [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)],
    [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin), (28 : Bin)],
    [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)],
    [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)],
    [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin), (29 : Bin)], [(29 : Bin)], [(29 : Bin)],
    [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)],
    [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)],
    [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin), (30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)],
    [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)],
    [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)],
    [(30 : Bin)], [(30 : Bin), (31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)],
    [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)],
    [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin), (32 : Bin)],
    [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)],
    [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)],
    [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin), (33 : Bin)], [(33 : Bin)], [(33 : Bin)],
    [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)],
    [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)],
    [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin), (34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)],
    [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)],
    [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)],
    [(34 : Bin)], [(34 : Bin), (35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)],
    [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)],
    [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin), (36 : Bin)],
    [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)],
    [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)],
    [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin), (37 : Bin)], [(37 : Bin)], [(37 : Bin)],
    [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)],
    [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)],
    [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin), (38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)],
    [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)],
    [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)],
    [(38 : Bin)], [(38 : Bin), (39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)],
    [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)],
    [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin), (40 : Bin)],
    [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)],
    [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)],
    [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin), (41 : Bin)], [(41 : Bin)], [(41 : Bin)],
    [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)],
    [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)],
    [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin), (42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)],
    [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)],
    [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)],
    [(42 : Bin)], [(42 : Bin), (43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)],
    [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)],
    [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin), (44 : Bin)],
    [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)],
    [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)],
    [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin), (45 : Bin)], [(45 : Bin)], [(45 : Bin)],
    [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)],
    [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)],
    [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin), (46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)],
    [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)],
    [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)],
    [(46 : Bin)], [(46 : Bin), (47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)],
    [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)],
    [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)]
  ]

def uOverlapList : Fin 512 → List Bin :=
  ![
    [(0 : Bin)], [(0 : Bin)], [(0 : Bin)], [(0 : Bin)], [(0 : Bin)], [(0 : Bin)], [(0 : Bin)], [(0 : Bin)],
    [(0 : Bin)], [(0 : Bin)], [(0 : Bin), (1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin)],
    [(1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin)], [(1 : Bin), (2 : Bin)], [(2 : Bin)], [(2 : Bin)],
    [(2 : Bin)], [(2 : Bin)], [(2 : Bin)], [(2 : Bin)], [(2 : Bin)], [(2 : Bin)], [(2 : Bin)], [(2 : Bin)],
    [(3 : Bin)], [(3 : Bin)], [(3 : Bin)], [(3 : Bin)], [(3 : Bin)], [(3 : Bin)], [(3 : Bin)], [(3 : Bin)],
    [(3 : Bin)], [(3 : Bin)], [(3 : Bin), (4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin)],
    [(4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin)], [(4 : Bin), (5 : Bin)], [(5 : Bin)], [(5 : Bin)],
    [(5 : Bin)], [(5 : Bin)], [(5 : Bin)], [(5 : Bin)], [(5 : Bin)], [(5 : Bin)], [(5 : Bin)], [(5 : Bin)],
    [(6 : Bin)], [(6 : Bin)], [(6 : Bin)], [(6 : Bin)], [(6 : Bin)], [(6 : Bin)], [(6 : Bin)], [(6 : Bin)],
    [(6 : Bin)], [(6 : Bin)], [(6 : Bin), (7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin)],
    [(7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin)], [(7 : Bin), (8 : Bin)], [(8 : Bin)], [(8 : Bin)],
    [(8 : Bin)], [(8 : Bin)], [(8 : Bin)], [(8 : Bin)], [(8 : Bin)], [(8 : Bin)], [(8 : Bin)], [(8 : Bin)],
    [(9 : Bin)], [(9 : Bin)], [(9 : Bin)], [(9 : Bin)], [(9 : Bin)], [(9 : Bin)], [(9 : Bin)], [(9 : Bin)],
    [(9 : Bin)], [(9 : Bin)], [(9 : Bin), (10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin)],
    [(10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin)], [(10 : Bin), (11 : Bin)], [(11 : Bin)], [(11 : Bin)],
    [(11 : Bin)], [(11 : Bin)], [(11 : Bin)], [(11 : Bin)], [(11 : Bin)], [(11 : Bin)], [(11 : Bin)], [(11 : Bin)],
    [(12 : Bin)], [(12 : Bin)], [(12 : Bin)], [(12 : Bin)], [(12 : Bin)], [(12 : Bin)], [(12 : Bin)], [(12 : Bin)],
    [(12 : Bin)], [(12 : Bin)], [(12 : Bin), (13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin)],
    [(13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin)], [(13 : Bin), (14 : Bin)], [(14 : Bin)], [(14 : Bin)],
    [(14 : Bin)], [(14 : Bin)], [(14 : Bin)], [(14 : Bin)], [(14 : Bin)], [(14 : Bin)], [(14 : Bin)], [(14 : Bin)],
    [(15 : Bin)], [(15 : Bin)], [(15 : Bin)], [(15 : Bin)], [(15 : Bin)], [(15 : Bin)], [(15 : Bin)], [(15 : Bin)],
    [(15 : Bin)], [(15 : Bin)], [(15 : Bin), (16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin)],
    [(16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin)], [(16 : Bin), (17 : Bin)], [(17 : Bin)], [(17 : Bin)],
    [(17 : Bin)], [(17 : Bin)], [(17 : Bin)], [(17 : Bin)], [(17 : Bin)], [(17 : Bin)], [(17 : Bin)], [(17 : Bin)],
    [(18 : Bin)], [(18 : Bin)], [(18 : Bin)], [(18 : Bin)], [(18 : Bin)], [(18 : Bin)], [(18 : Bin)], [(18 : Bin)],
    [(18 : Bin)], [(18 : Bin)], [(18 : Bin), (19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin)],
    [(19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin)], [(19 : Bin), (20 : Bin)], [(20 : Bin)], [(20 : Bin)],
    [(20 : Bin)], [(20 : Bin)], [(20 : Bin)], [(20 : Bin)], [(20 : Bin)], [(20 : Bin)], [(20 : Bin)], [(20 : Bin)],
    [(21 : Bin)], [(21 : Bin)], [(21 : Bin)], [(21 : Bin)], [(21 : Bin)], [(21 : Bin)], [(21 : Bin)], [(21 : Bin)],
    [(21 : Bin)], [(21 : Bin)], [(21 : Bin), (22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin)],
    [(22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin)], [(22 : Bin), (23 : Bin)], [(23 : Bin)], [(23 : Bin)],
    [(23 : Bin)], [(23 : Bin)], [(23 : Bin)], [(23 : Bin)], [(23 : Bin)], [(23 : Bin)], [(23 : Bin)], [(23 : Bin)],
    [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)], [(24 : Bin)],
    [(24 : Bin)], [(24 : Bin)], [(24 : Bin), (25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)],
    [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin)], [(25 : Bin), (26 : Bin)], [(26 : Bin)], [(26 : Bin)],
    [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)], [(26 : Bin)],
    [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)], [(27 : Bin)],
    [(27 : Bin)], [(27 : Bin)], [(27 : Bin), (28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)],
    [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin)], [(28 : Bin), (29 : Bin)], [(29 : Bin)], [(29 : Bin)],
    [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)], [(29 : Bin)],
    [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)], [(30 : Bin)],
    [(30 : Bin)], [(30 : Bin)], [(30 : Bin), (31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)],
    [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin)], [(31 : Bin), (32 : Bin)], [(32 : Bin)], [(32 : Bin)],
    [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)], [(32 : Bin)],
    [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)], [(33 : Bin)],
    [(33 : Bin)], [(33 : Bin)], [(33 : Bin), (34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)],
    [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin)], [(34 : Bin), (35 : Bin)], [(35 : Bin)], [(35 : Bin)],
    [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)], [(35 : Bin)],
    [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)], [(36 : Bin)],
    [(36 : Bin)], [(36 : Bin)], [(36 : Bin), (37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)],
    [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin)], [(37 : Bin), (38 : Bin)], [(38 : Bin)], [(38 : Bin)],
    [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)], [(38 : Bin)],
    [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)], [(39 : Bin)],
    [(39 : Bin)], [(39 : Bin)], [(39 : Bin), (40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)],
    [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin)], [(40 : Bin), (41 : Bin)], [(41 : Bin)], [(41 : Bin)],
    [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)], [(41 : Bin)],
    [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)], [(42 : Bin)],
    [(42 : Bin)], [(42 : Bin)], [(42 : Bin), (43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)],
    [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin)], [(43 : Bin), (44 : Bin)], [(44 : Bin)], [(44 : Bin)],
    [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)], [(44 : Bin)],
    [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)], [(45 : Bin)],
    [(45 : Bin)], [(45 : Bin)], [(45 : Bin), (46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)],
    [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin)], [(46 : Bin), (47 : Bin)], [(47 : Bin)], [(47 : Bin)],
    [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)], [(47 : Bin)]
  ]

def projectionPredicate (xy : XY) : Prop :=
  (41 ≤ xy.1.val ∧ 124 ≤ 2*xy.1.val + xy.2.val) ∨
  (xy.1.val = 40 ∧ 45 ≤ xy.2.val) ∨
  (xy.1.val = 39 ∧ xy.2.val = 47)

instance (xy : XY) : Decidable (projectionPredicate xy) := by
  unfold projectionPredicate
  infer_instance

def projectionPredicateList : List XY := [
  ((39 : Bin), (47 : Bin)), ((40 : Bin), (45 : Bin)), ((40 : Bin), (46 : Bin)), ((40 : Bin), (47 : Bin)), ((41 : Bin), (42 : Bin)), ((41 : Bin), (43 : Bin)), ((41 : Bin), (44 : Bin)), ((41 : Bin), (45 : Bin)),
  ((41 : Bin), (46 : Bin)), ((41 : Bin), (47 : Bin)), ((42 : Bin), (40 : Bin)), ((42 : Bin), (41 : Bin)), ((42 : Bin), (42 : Bin)), ((42 : Bin), (43 : Bin)), ((42 : Bin), (44 : Bin)), ((42 : Bin), (45 : Bin)),
  ((42 : Bin), (46 : Bin)), ((42 : Bin), (47 : Bin)), ((43 : Bin), (38 : Bin)), ((43 : Bin), (39 : Bin)), ((43 : Bin), (40 : Bin)), ((43 : Bin), (41 : Bin)), ((43 : Bin), (42 : Bin)), ((43 : Bin), (43 : Bin)),
  ((43 : Bin), (44 : Bin)), ((43 : Bin), (45 : Bin)), ((43 : Bin), (46 : Bin)), ((43 : Bin), (47 : Bin)), ((44 : Bin), (36 : Bin)), ((44 : Bin), (37 : Bin)), ((44 : Bin), (38 : Bin)), ((44 : Bin), (39 : Bin)),
  ((44 : Bin), (40 : Bin)), ((44 : Bin), (41 : Bin)), ((44 : Bin), (42 : Bin)), ((44 : Bin), (43 : Bin)), ((44 : Bin), (44 : Bin)), ((44 : Bin), (45 : Bin)), ((44 : Bin), (46 : Bin)), ((44 : Bin), (47 : Bin)),
  ((45 : Bin), (34 : Bin)), ((45 : Bin), (35 : Bin)), ((45 : Bin), (36 : Bin)), ((45 : Bin), (37 : Bin)), ((45 : Bin), (38 : Bin)), ((45 : Bin), (39 : Bin)), ((45 : Bin), (40 : Bin)), ((45 : Bin), (41 : Bin)),
  ((45 : Bin), (42 : Bin)), ((45 : Bin), (43 : Bin)), ((45 : Bin), (44 : Bin)), ((45 : Bin), (45 : Bin)), ((45 : Bin), (46 : Bin)), ((45 : Bin), (47 : Bin)), ((46 : Bin), (32 : Bin)), ((46 : Bin), (33 : Bin)),
  ((46 : Bin), (34 : Bin)), ((46 : Bin), (35 : Bin)), ((46 : Bin), (36 : Bin)), ((46 : Bin), (37 : Bin)), ((46 : Bin), (38 : Bin)), ((46 : Bin), (39 : Bin)), ((46 : Bin), (40 : Bin)), ((46 : Bin), (41 : Bin)),
  ((46 : Bin), (42 : Bin)), ((46 : Bin), (43 : Bin)), ((46 : Bin), (44 : Bin)), ((46 : Bin), (45 : Bin)), ((46 : Bin), (46 : Bin)), ((46 : Bin), (47 : Bin)), ((47 : Bin), (30 : Bin)), ((47 : Bin), (31 : Bin)),
  ((47 : Bin), (32 : Bin)), ((47 : Bin), (33 : Bin)), ((47 : Bin), (34 : Bin)), ((47 : Bin), (35 : Bin)), ((47 : Bin), (36 : Bin)), ((47 : Bin), (37 : Bin)), ((47 : Bin), (38 : Bin)), ((47 : Bin), (39 : Bin)),
  ((47 : Bin), (40 : Bin)), ((47 : Bin), (41 : Bin)), ((47 : Bin), (42 : Bin)), ((47 : Bin), (43 : Bin)), ((47 : Bin), (44 : Bin)), ((47 : Bin), (45 : Bin)), ((47 : Bin), (46 : Bin)), ((47 : Bin), (47 : Bin))
]

def projectionPredicateSet : Finset XY := projectionPredicateList.toFinset

theorem projectionPredicateList_nodup : projectionPredicateList.Nodup := by
  decide +kernel

theorem projectionPredicateSet_card : projectionPredicateSet.card = 88 := by
  rw [projectionPredicateSet, List.toFinset_card_of_nodup projectionPredicateList_nodup]
  decide

theorem projectionPredicate_to_list {xy : XY} (hp : projectionPredicate xy) :
    xy ∈ projectionPredicateList := by
  decide +kernel +revert

theorem e0ProjectionList_predicate :
    ∀ xy ∈ e0ProjectionKeyList, projectionPredicate xy := by
  decide +kernel +revert

theorem e1ProjectionList_predicate :
    ∀ xy ∈ e1ProjectionKeyList, projectionPredicate xy := by
  decide +kernel +revert

theorem projectionKeys_subset_predicateSet :
    projectionKeys ⊆ projectionPredicateSet := by
  intro xy hxy
  have hu : xy ∈ e0ProjectionKeys ∨ xy ∈ e1ProjectionKeys := Finset.mem_union.mp hxy
  have hp : projectionPredicate xy := by
    rcases hu with h0 | h1
    · exact e0ProjectionList_predicate xy (by simpa [e0ProjectionKeys] using h0)
    · exact e1ProjectionList_predicate xy (by simpa [e1ProjectionKeys] using h1)
  exact List.mem_toFinset.mpr (projectionPredicate_to_list hp)

theorem projectionKeys_eq_predicateSet : projectionKeys = projectionPredicateSet :=
  Finset.eq_of_subset_of_card_le projectionKeys_subset_predicateSet (by
    rw [projectionPredicateSet_card, projection_union_count])


def tFineIndex (r : Row) : Fin 512 :=
  ⟨(indices r).1, (indices_bounds r).1⟩

def uFineIndex (r : Row) : Fin 512 :=
  ⟨(indices r).2, (indices_bounds r).2.2⟩


end ImbalancedChen.F096ActualParentProjection
