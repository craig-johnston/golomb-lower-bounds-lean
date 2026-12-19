import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31350 : Forces 13 101 9 [1,0,6,0,0,0,7,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step121758 : Forces 13 101 11 [1,8,6,0,0,0,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step121759 : Forces 13 101 11 [1,8,6,10,0,0,7,4,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x32992940949c89a2948),(1,p 0x5d325281a294a)] ?_
  decide +kernel

theorem step283038 : Forces 13 101 13 [1,8,6,0,10,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step283039 : Forces 13 101 13 [1,8,6,12,10,0,7,4,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step283040 : Forces 13 101 13 [1,8,6,0,10,12,7,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step283041 : Forces 13 101 13 [1,8,6,0,10,0,7,4,12,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step283042 : Forces 13 101 13 [1,8,6,0,10,0,7,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194330 : Forces 13 101 12 [1,8,6,0,10,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283039⟩, True.intro⟩, step283040⟩, True.intro⟩, True.intro⟩, step283041⟩, step283042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121760 : Forces 13 101 11 [1,8,6,0,10,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194330
  decide +kernel

theorem step121761 : Forces 13 101 11 [1,8,6,0,0,10,7,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c6962106)] ?_
  decide +kernel

theorem step121762 : Forces 13 101 11 [1,8,6,0,0,0,7,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121763 : Forces 13 101 11 [1,8,6,0,0,0,7,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66460 : Forces 13 101 10 [1,8,6,0,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121759⟩, step121760⟩, step121761⟩, True.intro⟩, True.intro⟩, step121762⟩, step121763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31351 : Forces 13 101 9 [1,8,6,0,0,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66460
  decide +kernel

theorem step66461 : Forces 13 101 10 [1,0,6,8,0,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66462 : Forces 13 101 10 [1,9,6,8,0,0,7,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66463 : Forces 13 101 10 [1,0,6,8,9,0,7,4,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step121764 : Forces 13 101 11 [1,0,6,8,0,9,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121765 : Forces 13 101 11 [1,10,6,8,0,9,7,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121766 : Forces 13 101 11 [1,0,6,8,10,9,7,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121767 : Forces 13 101 11 [1,0,6,8,0,9,7,4,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step121768 : Forces 13 101 11 [1,0,6,8,0,9,7,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x64c4a04a4e252622394818a3122082),(385,p 0x12948d14a40e1882),(1923,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step66464 : Forces 13 101 10 [1,0,6,8,0,9,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121765⟩, True.intro⟩, True.intro⟩, step121766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121767⟩, step121768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66465 : Forces 13 101 10 [1,0,6,8,0,0,7,4,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66466 : Forces 13 101 10 [1,0,6,8,0,0,7,4,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31352 : Forces 13 101 9 [1,0,6,8,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66462⟩, True.intro⟩, True.intro⟩, step66463⟩, step66464⟩, True.intro⟩, True.intro⟩, step66465⟩, step66466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66467 : Forces 13 101 10 [1,0,6,0,8,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step283043 : Forces 13 101 13 [1,9,6,0,8,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365681 : Forces 13 101 14 [1,9,6,12,8,0,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365682 : Forces 13 101 14 [1,9,6,12,8,13,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step412516 : Forces 13 101 15 [1,9,6,12,8,0,7,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412517 : Forces 13 101 15 [1,9,6,12,8,14,7,4,13,0,2,3] [] Required := by
  refine priced 9999 [(3333,p 0x6294)] ?_
  decide +kernel

theorem step412518 : Forces 13 101 15 [1,9,6,12,8,0,7,4,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365683 : Forces 13 101 14 [1,9,6,12,8,0,7,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365684 : Forces 13 101 14 [1,9,6,12,8,0,7,4,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283044 : Forces 13 101 13 [1,9,6,12,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365682⟩, True.intro⟩, True.intro⟩, step365683⟩, step365684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365685 : Forces 13 101 14 [1,9,6,0,8,12,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365686 : Forces 13 101 14 [1,9,6,13,8,12,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step412519 : Forces 13 101 15 [1,9,6,0,8,12,7,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412520 : Forces 13 101 15 [1,9,6,14,8,12,7,4,13,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step412521 : Forces 13 101 15 [1,9,6,0,8,12,7,4,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365687 : Forces 13 101 14 [1,9,6,0,8,12,7,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365688 : Forces 13 101 14 [1,9,6,0,8,12,7,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283045 : Forces 13 101 13 [1,9,6,0,8,12,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365687⟩, step365688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283046 : Forces 13 101 13 [1,9,6,0,8,0,7,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283047 : Forces 13 101 13 [1,9,6,0,8,0,7,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step194331 : Forces 13 101 12 [1,9,6,0,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283044⟩, True.intro⟩, step283045⟩, True.intro⟩, True.intro⟩, step283046⟩, step283047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121769 : Forces 13 101 11 [1,9,6,0,8,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194331
  decide +kernel

theorem step66468 : Forces 13 101 10 [1,9,6,0,8,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121769
  decide +kernel

theorem step121770 : Forces 13 101 11 [1,0,6,9,8,0,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step121771 : Forces 13 101 11 [1,10,6,9,8,0,7,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121772 : Forces 13 101 11 [1,0,6,9,8,10,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step121773 : Forces 13 101 11 [1,0,6,9,8,0,7,4,10,0,2,3] [] Required := by
  refine priced 10002 [(179,p 0xc98a48c520628e4c931439881cc3162882),(714,p 0xc98a48c5205a8e4c8314398818c3162882),(714,p 0x18c60e1882)] ?_
  decide +kernel

theorem step121774 : Forces 13 101 11 [1,0,6,9,8,0,7,4,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66469 : Forces 13 101 10 [1,0,6,9,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121772⟩, True.intro⟩, True.intro⟩, step121773⟩, step121774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66470 : Forces 13 101 10 [1,0,6,0,8,9,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66471 : Forces 13 101 10 [1,0,6,0,8,0,7,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66472 : Forces 13 101 10 [1,0,6,0,8,0,7,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31353 : Forces 13 101 9 [1,0,6,0,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66468⟩, True.intro⟩, step66469⟩, True.intro⟩, step66470⟩, True.intro⟩, True.intro⟩, step66471⟩, step66472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31354 : Forces 13 101 9 [1,0,6,0,0,8,7,4,0,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step31355 : Forces 13 101 9 [1,0,6,0,0,0,7,4,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31356 : Forces 13 101 9 [1,0,6,0,0,0,7,4,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939344f1883162882),(715,p 0x4a523cb10840a1082),(1428,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step14223 : Forces 13 101 8 [1,0,6,0,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31351⟩, True.intro⟩, step31352⟩, step31353⟩, step31354⟩, True.intro⟩, True.intro⟩, step31355⟩, step31356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31357 : Forces 13 101 9 [1,0,6,0,0,0,0,4,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step31358 : Forces 13 101 9 [1,8,6,0,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x32629231482a9a268c41852082902),(271,p 0x3262923148269a268a41852082902),(540,p 0x32629231482699e58a41842082102),(1622,p 0x1e6962108),(540,p 0x1a294a)] ?_
  decide +kernel

theorem step31359 : Forces 13 101 9 [1,0,6,8,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 10003 [(259,p 0x32629231482a9a2394818a3162882),(517,p 0x32629231482699e314818a3162882),(345,p 0x3262922d482699e314814a3122082),(431,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step31360 : Forces 13 101 9 [1,0,6,0,8,0,0,4,7,0,2,3] [] Required := by
  refine priced 51 [(1,p 0x32629231482e992628f1883162882),(2,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66473 : Forces 13 101 10 [1,0,6,0,0,8,0,4,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step283048 : Forces 13 101 13 [1,9,6,0,0,8,0,4,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step365689 : Forces 13 101 14 [1,9,6,12,0,8,0,4,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365690 : Forces 13 101 14 [1,9,6,12,13,8,0,4,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step412522 : Forces 13 101 15 [1,9,6,12,0,8,13,4,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412523 : Forces 13 101 15 [1,9,6,12,14,8,13,4,7,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step412524 : Forces 13 101 15 [1,9,6,12,0,8,13,4,7,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365691 : Forces 13 101 14 [1,9,6,12,0,8,13,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step412522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365692 : Forces 13 101 14 [1,9,6,12,0,8,0,4,7,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283049 : Forces 13 101 13 [1,9,6,12,0,8,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step365689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365690⟩, True.intro⟩, step365691⟩, True.intro⟩, True.intro⟩, step365692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365693 : Forces 13 101 14 [1,9,6,0,12,8,0,4,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365694 : Forces 13 101 14 [1,9,6,13,12,8,0,4,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step412525 : Forces 13 101 15 [1,9,6,0,12,8,13,4,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412526 : Forces 13 101 15 [1,9,6,14,12,8,13,4,7,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step412527 : Forces 13 101 15 [1,9,6,0,12,8,13,4,7,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365695 : Forces 13 101 14 [1,9,6,0,12,8,13,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step412525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365696 : Forces 13 101 14 [1,9,6,0,12,8,0,4,7,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283050 : Forces 13 101 13 [1,9,6,0,12,8,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step365693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365694⟩, True.intro⟩, True.intro⟩, step365695⟩, True.intro⟩, True.intro⟩, step365696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283051 : Forces 13 101 13 [1,9,6,0,0,8,12,4,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step283052 : Forces 13 101 13 [1,9,6,0,0,8,0,4,7,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step194332 : Forces 13 101 12 [1,9,6,0,0,8,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step283048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283049⟩, step283050⟩, True.intro⟩, step283051⟩, True.intro⟩, True.intro⟩, step283052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121775 : Forces 13 101 11 [1,9,6,0,0,8,0,4,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step194332
  decide +kernel

theorem step66474 : Forces 13 101 10 [1,9,6,0,0,8,0,4,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121775
  decide +kernel

theorem step66475 : Forces 13 101 10 [1,0,6,9,0,8,0,4,7,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66476 : Forces 13 101 10 [1,0,6,0,9,8,0,4,7,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66477 : Forces 13 101 10 [1,0,6,0,0,8,9,4,7,0,2,3] [] Required := by
  refine priced 10002 [(312,p 0xc98a48c520628e4cf1c83162882),(626,p 0x64c5245a9044d1483122082),(625,p 0x5a9434910830e1882),(312,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step66478 : Forces 13 101 10 [1,0,6,0,0,8,0,4,7,9,2,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step31361 : Forces 13 101 9 [1,0,6,0,0,8,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step66473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66474⟩, True.intro⟩, step66475⟩, step66476⟩, True.intro⟩, step66477⟩, True.intro⟩, True.intro⟩, step66478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31362 : Forces 13 101 9 [1,0,6,0,0,0,8,4,7,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31363 : Forces 13 101 9 [1,0,6,0,0,0,0,4,7,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step14224 : Forces 13 101 8 [1,0,6,0,0,0,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step31357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31358⟩, True.intro⟩, step31359⟩, step31360⟩, step31361⟩, step31362⟩, True.intro⟩, True.intro⟩, step31363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31364 : Forces 13 101 9 [1,0,6,0,0,0,0,4,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step31365 : Forces 13 101 9 [1,8,6,0,0,0,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step31366 : Forces 13 101 9 [1,0,6,8,0,0,0,4,0,7,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282689e314818a3122082),(1,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step121776 : Forces 13 101 11 [1,0,6,0,8,0,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step121777 : Forces 13 101 11 [1,10,6,0,8,0,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc98941344831468a41852082902),(2105,p 0x1e318c)] ?_
  decide +kernel

theorem step121778 : Forces 13 101 11 [1,0,6,10,8,0,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step194333 : Forces 13 101 12 [1,0,6,0,8,10,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step194334 : Forces 13 101 12 [1,11,6,0,8,10,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194335 : Forces 13 101 12 [1,0,6,11,8,10,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step194336 : Forces 13 101 12 [1,0,6,0,8,10,11,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19312812938d1883122082),(555,p 0x19312812938d1483122082),(1667,p 0x10840a1082)] ?_
  decide +kernel

theorem step194337 : Forces 13 101 12 [1,0,6,0,8,10,0,4,11,7,2,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step121779 : Forces 13 101 11 [1,0,6,0,8,10,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194334⟩, True.intro⟩, step194335⟩, True.intro⟩, True.intro⟩, step194336⟩, True.intro⟩, step194337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121780 : Forces 13 101 11 [1,0,6,0,8,0,10,4,0,7,2,3] [] Required := by
  refine priced 9998 [(357,p 0xc98940a49c890628d1883122082),(357,p 0xc98940949c890628d1883122082),(357,p 0xc98940949c890628d1483122082),(1786,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step121781 : Forces 13 101 11 [1,0,6,0,8,0,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step66479 : Forces 13 101 10 [1,0,6,0,8,0,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step121776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121777⟩, True.intro⟩, step121778⟩, True.intro⟩, step121779⟩, step121780⟩, True.intro⟩, step121781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31367 : Forces 13 101 9 [1,0,6,0,8,0,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66479
  decide +kernel

theorem step121782 : Forces 13 101 11 [1,0,6,0,0,8,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step121783 : Forces 13 101 11 [1,10,6,0,0,8,0,4,0,7,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step121784 : Forces 13 101 11 [1,0,6,10,0,8,0,4,0,7,2,3] [] Required := by
  refine priced 10001 [(769,p 0xc98941320e622314818a3122082),(385,p 0xc98941120e61e314814a3122082),(1154,p 0x41ce14a50a1082),(384,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step194338 : Forces 13 101 12 [1,0,6,0,10,8,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step194339 : Forces 13 101 12 [1,11,6,0,10,8,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194340 : Forces 13 101 12 [1,0,6,11,10,8,0,4,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc20e5122082),(1,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step194341 : Forces 13 101 12 [1,0,6,0,10,8,11,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19312812938d1883122082),(555,p 0x19312812938d1483122082),(1667,p 0x10840a1082)] ?_
  decide +kernel

theorem step194342 : Forces 13 101 12 [1,0,6,0,10,8,0,4,11,7,2,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step121785 : Forces 13 101 11 [1,0,6,0,10,8,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194339⟩, True.intro⟩, step194340⟩, True.intro⟩, True.intro⟩, step194341⟩, True.intro⟩, step194342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121786 : Forces 13 101 11 [1,0,6,0,0,8,10,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x64c4a04a4e44d1883122082),(555,p 0x64c4a04a4e44d1483122082),(1667,p 0xb10840a1082)] ?_
  decide +kernel

theorem step121787 : Forces 13 101 11 [1,0,6,0,0,8,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step66480 : Forces 13 101 10 [1,0,6,0,0,8,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step121782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121783⟩, True.intro⟩, step121784⟩, step121785⟩, True.intro⟩, step121786⟩, True.intro⟩, step121787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31368 : Forces 13 101 9 [1,0,6,0,0,8,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66480
  decide +kernel

theorem step31369 : Forces 13 101 9 [1,0,6,0,0,0,8,4,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31370 : Forces 13 101 9 [1,0,6,0,0,0,0,4,8,7,2,3] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step14225 : Forces 13 101 8 [1,0,6,0,0,0,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step31364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31365⟩, True.intro⟩, step31366⟩, step31367⟩, step31368⟩, step31369⟩, True.intro⟩, step31370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14226 : Forces 13 101 8 [1,0,0,6,0,0,0,4,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step66481 : Forces 13 101 10 [1,7,0,6,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step121788 : Forces 13 101 11 [1,7,9,6,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step121789 : Forces 13 101 11 [1,7,9,6,10,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step194343 : Forces 13 101 12 [1,7,9,6,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194344 : Forces 13 101 12 [1,7,9,6,11,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step194345 : Forces 13 101 12 [1,7,9,6,0,10,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194346 : Forces 13 101 12 [1,7,9,6,0,10,0,4,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step194347 : Forces 13 101 12 [1,7,9,6,0,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121790 : Forces 13 101 11 [1,7,9,6,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194344⟩, True.intro⟩, step194345⟩, True.intro⟩, step194346⟩, step194347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121791 : Forces 13 101 11 [1,7,9,6,0,0,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step194348 : Forces 13 101 12 [1,7,9,6,0,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step194349 : Forces 13 101 12 [1,7,9,6,11,0,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step283053 : Forces 13 101 13 [1,7,9,6,0,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283054 : Forces 13 101 13 [1,7,9,6,12,11,0,4,10,0,2,3] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step283055 : Forces 13 101 13 [1,7,9,6,0,11,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step283056 : Forces 13 101 13 [1,7,9,6,0,11,0,4,10,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194350 : Forces 13 101 12 [1,7,9,6,0,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283054⟩, True.intro⟩, step283055⟩, True.intro⟩, True.intro⟩, step283056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194351 : Forces 13 101 12 [1,7,9,6,0,0,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194352 : Forces 13 101 12 [1,7,9,6,0,0,0,4,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121792 : Forces 13 101 11 [1,7,9,6,0,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194349⟩, step194350⟩, step194351⟩, True.intro⟩, True.intro⟩, step194352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121793 : Forces 13 101 11 [1,7,9,6,0,0,0,4,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66482 : Forces 13 101 10 [1,7,9,6,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121789⟩, step121790⟩, step121791⟩, True.intro⟩, step121792⟩, step121793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121794 : Forces 13 101 11 [1,7,0,6,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step194353 : Forces 13 101 12 [1,7,10,6,9,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step194354 : Forces 13 101 12 [1,7,10,6,9,11,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step194355 : Forces 13 101 12 [1,7,10,6,9,0,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194356 : Forces 13 101 12 [1,7,10,6,9,0,0,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step194357 : Forces 13 101 12 [1,7,10,6,9,0,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121795 : Forces 13 101 11 [1,7,10,6,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194354⟩, step194355⟩, True.intro⟩, step194356⟩, step194357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194358 : Forces 13 101 12 [1,7,0,6,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194359 : Forces 13 101 12 [1,7,11,6,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step194360 : Forces 13 101 12 [1,7,0,6,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194361 : Forces 13 101 12 [1,7,0,6,9,10,0,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step283057 : Forces 13 101 13 [1,7,0,6,9,10,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step283058 : Forces 13 101 13 [1,7,12,6,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step283059 : Forces 13 101 13 [1,7,0,6,9,10,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283060 : Forces 13 101 13 [1,7,0,6,9,10,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194362 : Forces 13 101 12 [1,7,0,6,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283059⟩, True.intro⟩, step283060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121796 : Forces 13 101 11 [1,7,0,6,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194360⟩, True.intro⟩, step194361⟩, step194362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194363 : Forces 13 101 12 [1,7,0,6,9,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283061 : Forces 13 101 13 [1,7,11,6,9,0,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step283062 : Forces 13 101 13 [1,7,11,6,9,12,10,4,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step283063 : Forces 13 101 13 [1,7,11,6,9,0,10,4,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step283064 : Forces 13 101 13 [1,7,11,6,9,0,10,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194364 : Forces 13 101 12 [1,7,11,6,9,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283062⟩, True.intro⟩, True.intro⟩, step283063⟩, step283064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283065 : Forces 13 101 13 [1,7,0,6,9,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283066 : Forces 13 101 13 [1,7,12,6,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step283067 : Forces 13 101 13 [1,7,0,6,9,11,10,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283068 : Forces 13 101 13 [1,7,0,6,9,11,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194365 : Forces 13 101 12 [1,7,0,6,9,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283067⟩, step283068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194366 : Forces 13 101 12 [1,7,0,6,9,0,10,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step283069 : Forces 13 101 13 [1,7,0,6,9,0,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283070 : Forces 13 101 13 [1,7,12,6,9,0,10,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step449583 : Forces 13 101 18 [1,7,0,6,9,12,10,4,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449584 : Forces 13 101 18 [1,7,17,6,9,12,10,4,0,11,2,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step449585 : Forces 13 101 18 [1,7,0,6,9,12,10,4,17,11,2,3] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step445773 : Forces 13 101 17 [1,7,0,6,9,12,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step449583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435960 : Forces 13 101 16 [1,7,0,6,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445773
  decide +kernel

theorem step412528 : Forces 13 101 15 [1,7,0,6,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step435960
  decide +kernel

theorem step365697 : Forces 13 101 14 [1,7,0,6,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412528
  decide +kernel

theorem step283071 : Forces 13 101 13 [1,7,0,6,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365697
  decide +kernel

theorem step283072 : Forces 13 101 13 [1,7,0,6,9,0,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194367 : Forces 13 101 12 [1,7,0,6,9,0,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283070⟩, True.intro⟩, True.intro⟩, step283071⟩, True.intro⟩, True.intro⟩, step283072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121797 : Forces 13 101 11 [1,7,0,6,9,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194364⟩, True.intro⟩, True.intro⟩, step194365⟩, True.intro⟩, True.intro⟩, step194366⟩, step194367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194368 : Forces 13 101 12 [1,7,0,6,9,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step194369 : Forces 13 101 12 [1,7,11,6,9,0,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x32629231482699062873103186),(278,p 0x19314918a4134473143188)] ?_
  decide +kernel

theorem step283073 : Forces 13 101 13 [1,7,0,6,9,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283074 : Forces 13 101 13 [1,7,12,6,9,11,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step283075 : Forces 13 101 13 [1,7,0,6,9,11,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283076 : Forces 13 101 13 [1,7,0,6,9,11,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194370 : Forces 13 101 12 [1,7,0,6,9,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283075⟩, True.intro⟩, True.intro⟩, step283076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194371 : Forces 13 101 12 [1,7,0,6,9,0,11,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194372 : Forces 13 101 12 [1,7,0,6,9,0,0,4,10,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step121798 : Forces 13 101 11 [1,7,0,6,9,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194369⟩, True.intro⟩, True.intro⟩, step194370⟩, step194371⟩, True.intro⟩, True.intro⟩, step194372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121799 : Forces 13 101 11 [1,7,0,6,9,0,0,4,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66483 : Forces 13 101 10 [1,7,0,6,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121795⟩, True.intro⟩, True.intro⟩, step121796⟩, step121797⟩, True.intro⟩, step121798⟩, step121799⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
