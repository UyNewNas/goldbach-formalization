#!/usr/bin/env python3
"""Use the existing audited runner with the production local-block engine."""
import g19_verify as V
import g19_production as P
if __name__=="__main__":
    V.main(generator=P,common=V.COMMON+["P2OriginalSaving19IntegerGap","P2OriginalSaving19IntegerRowCheck","P2OriginalSaving19RankSound"],engine="production")
