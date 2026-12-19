import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43218 : Forces 13 101 9 [1,0,7,0,0,0,6,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step233630 : Forces 13 101 12 [1,8,7,0,0,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step328704 : Forces 13 101 13 [1,8,7,11,0,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step394307 : Forces 13 101 14 [1,8,7,11,12,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394308 : Forces 13 101 14 [1,8,7,11,12,13,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394309 : Forces 13 101 14 [1,8,7,11,12,0,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step394310 : Forces 13 101 14 [1,8,7,11,12,0,6,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328705 : Forces 13 101 13 [1,8,7,11,12,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394308⟩, True.intro⟩, True.intro⟩, step394309⟩, step394310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328706 : Forces 13 101 13 [1,8,7,11,0,12,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step328707 : Forces 13 101 13 [1,8,7,11,0,0,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328708 : Forces 13 101 13 [1,8,7,11,0,0,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233631 : Forces 13 101 12 [1,8,7,11,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328705⟩, step328706⟩, True.intro⟩, True.intro⟩, step328707⟩, step328708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328709 : Forces 13 101 13 [1,8,7,0,11,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step394311 : Forces 13 101 14 [1,8,7,12,11,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394312 : Forces 13 101 14 [1,8,7,12,11,13,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394313 : Forces 13 101 14 [1,8,7,12,11,0,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step394314 : Forces 13 101 14 [1,8,7,12,11,0,6,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328710 : Forces 13 101 13 [1,8,7,12,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394312⟩, True.intro⟩, True.intro⟩, step394313⟩, step394314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328711 : Forces 13 101 13 [1,8,7,0,11,12,6,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step328712 : Forces 13 101 13 [1,8,7,0,11,0,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328713 : Forces 13 101 13 [1,8,7,0,11,0,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233632 : Forces 13 101 12 [1,8,7,0,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328710⟩, True.intro⟩, step328711⟩, True.intro⟩, True.intro⟩, step328712⟩, step328713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233633 : Forces 13 101 12 [1,8,7,0,0,11,6,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x32992940949c6962106)] ?_
  decide +kernel

theorem step233634 : Forces 13 101 12 [1,8,7,0,0,0,6,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233635 : Forces 13 101 12 [1,8,7,0,0,0,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152812 : Forces 13 101 11 [1,8,7,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233631⟩, step233632⟩, step233633⟩, True.intro⟩, True.intro⟩, step233634⟩, step233635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89886 : Forces 13 101 10 [1,8,7,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152812
  decide +kernel

theorem step43219 : Forces 13 101 9 [1,8,7,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89886
  decide +kernel

theorem step89887 : Forces 13 101 10 [1,0,7,8,0,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89888 : Forces 13 101 10 [1,9,7,8,0,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233636 : Forces 13 101 12 [1,0,7,8,9,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394315 : Forces 13 101 14 [1,11,7,8,9,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394316 : Forces 13 101 14 [1,11,7,8,9,13,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394317 : Forces 13 101 14 [1,11,7,8,9,0,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step394318 : Forces 13 101 14 [1,11,7,8,9,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328714 : Forces 13 101 13 [1,11,7,8,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394316⟩, True.intro⟩, True.intro⟩, step394317⟩, step394318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233637 : Forces 13 101 12 [1,11,7,8,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328714
  decide +kernel

theorem step233638 : Forces 13 101 12 [1,0,7,8,9,11,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step233639 : Forces 13 101 12 [1,0,7,8,9,0,6,4,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step233640 : Forces 13 101 12 [1,0,7,8,9,0,6,4,0,11,3,2] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e4c831441881cc3162882),(341,p 0x4a521cc60e1882),(227,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step152813 : Forces 13 101 11 [1,0,7,8,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233638⟩, True.intro⟩, True.intro⟩, step233639⟩, step233640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89889 : Forces 13 101 10 [1,0,7,8,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152813
  decide +kernel

theorem step89890 : Forces 13 101 10 [1,0,7,8,0,9,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89891 : Forces 13 101 10 [1,0,7,8,0,0,6,4,9,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89892 : Forces 13 101 10 [1,0,7,8,0,0,6,4,0,9,3,2] [] Required := by
  refine priced 10004 [(690,p 0xc98940c49c9a2414818a3162882),(517,p 0x992940f14a50e1882),(172,p 0xf14a50a1082),(1035,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step43220 : Forces 13 101 9 [1,0,7,8,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89888⟩, True.intro⟩, True.intro⟩, step89889⟩, step89890⟩, True.intro⟩, True.intro⟩, step89891⟩, step89892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89893 : Forces 13 101 10 [1,0,7,0,8,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step89894 : Forces 13 101 10 [1,9,7,0,8,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233641 : Forces 13 101 12 [1,0,7,9,8,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394319 : Forces 13 101 14 [1,11,7,9,8,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394320 : Forces 13 101 14 [1,11,7,9,8,13,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394321 : Forces 13 101 14 [1,11,7,9,8,0,6,4,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step394322 : Forces 13 101 14 [1,11,7,9,8,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328715 : Forces 13 101 13 [1,11,7,9,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394320⟩, True.intro⟩, True.intro⟩, step394321⟩, step394322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233642 : Forces 13 101 12 [1,11,7,9,8,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328715
  decide +kernel

theorem step233643 : Forces 13 101 12 [1,0,7,9,8,11,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step233644 : Forces 13 101 12 [1,0,7,9,8,0,6,4,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c8314418818c3162882)] ?_
  decide +kernel

theorem step233645 : Forces 13 101 12 [1,0,7,9,8,0,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152814 : Forces 13 101 11 [1,0,7,9,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233643⟩, True.intro⟩, True.intro⟩, step233644⟩, step233645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89895 : Forces 13 101 10 [1,0,7,9,8,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152814
  decide +kernel

theorem step89896 : Forces 13 101 10 [1,0,7,0,8,9,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step89897 : Forces 13 101 10 [1,0,7,0,8,0,6,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step233646 : Forces 13 101 12 [1,0,7,0,8,0,6,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step233647 : Forces 13 101 12 [1,11,7,0,8,0,6,4,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step233648 : Forces 13 101 12 [1,0,7,11,8,0,6,4,0,9,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step233649 : Forces 13 101 12 [1,0,7,0,8,11,6,4,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e2d261292911c83162882),(1363,p 0x992940b10830e1882),(455,p 0xa1082)] ?_
  decide +kernel

theorem step233650 : Forces 13 101 12 [1,0,7,0,8,0,6,4,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step152815 : Forces 13 101 11 [1,0,7,0,8,0,6,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233647⟩, True.intro⟩, step233648⟩, True.intro⟩, step233649⟩, True.intro⟩, True.intro⟩, step233650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89898 : Forces 13 101 10 [1,0,7,0,8,0,6,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step152815
  decide +kernel

theorem step43221 : Forces 13 101 9 [1,0,7,0,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89894⟩, True.intro⟩, step89895⟩, True.intro⟩, step89896⟩, True.intro⟩, True.intro⟩, step89897⟩, step89898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43222 : Forces 13 101 9 [1,0,7,0,0,8,6,4,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(667,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step43223 : Forces 13 101 9 [1,0,7,0,0,0,6,4,8,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43224 : Forces 13 101 9 [1,0,7,0,0,0,6,4,0,8,3,2] [] Required := by
  refine priced 10000 [(577,p 0x19312818939344f1883162882),(192,p 0x19312818939344f1483122082),(385,p 0x3cb10840a1082),(1731,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step19336 : Forces 13 101 8 [1,0,7,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43219⟩, True.intro⟩, step43220⟩, step43221⟩, step43222⟩, True.intro⟩, True.intro⟩, step43223⟩, step43224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43225 : Forces 13 101 9 [1,0,0,7,0,0,6,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step233651 : Forces 13 101 12 [1,8,0,7,0,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step328716 : Forces 13 101 13 [1,8,11,7,0,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step328717 : Forces 13 101 13 [1,8,11,7,12,0,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step328718 : Forces 13 101 13 [1,8,11,7,0,12,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step394323 : Forces 13 101 14 [1,8,11,7,0,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step394324 : Forces 13 101 14 [1,8,11,7,13,0,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394325 : Forces 13 101 14 [1,8,11,7,0,13,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394326 : Forces 13 101 14 [1,8,11,7,0,0,6,4,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328719 : Forces 13 101 13 [1,8,11,7,0,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394324⟩, step394325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394327 : Forces 13 101 14 [1,8,11,7,0,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step394328 : Forces 13 101 14 [1,8,11,7,13,0,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394329 : Forces 13 101 14 [1,8,11,7,0,13,6,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394330 : Forces 13 101 14 [1,8,11,7,0,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328720 : Forces 13 101 13 [1,8,11,7,0,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394328⟩, step394329⟩, True.intro⟩, True.intro⟩, step394330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233652 : Forces 13 101 12 [1,8,11,7,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328717⟩, step328718⟩, True.intro⟩, True.intro⟩, step328719⟩, step328720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328721 : Forces 13 101 13 [1,8,0,7,11,0,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step394331 : Forces 13 101 14 [1,8,12,7,11,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394332 : Forces 13 101 14 [1,8,12,7,11,13,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step428341 : Forces 13 101 15 [1,8,12,7,11,0,6,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428342 : Forces 13 101 15 [1,8,12,7,11,14,6,4,13,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428343 : Forces 13 101 15 [1,8,12,7,11,0,6,4,13,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394333 : Forces 13 101 14 [1,8,12,7,11,0,6,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394334 : Forces 13 101 14 [1,8,12,7,11,0,6,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328722 : Forces 13 101 13 [1,8,12,7,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394332⟩, True.intro⟩, True.intro⟩, step394333⟩, step394334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328723 : Forces 13 101 13 [1,8,0,7,11,12,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step394335 : Forces 13 101 14 [1,8,0,7,11,0,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394336 : Forces 13 101 14 [1,8,13,7,11,0,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step394337 : Forces 13 101 14 [1,8,0,7,11,13,6,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step394338 : Forces 13 101 14 [1,8,0,7,11,0,6,4,12,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328724 : Forces 13 101 13 [1,8,0,7,11,0,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394336⟩, True.intro⟩, True.intro⟩, step394337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394339 : Forces 13 101 14 [1,8,0,7,11,0,6,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428344 : Forces 13 101 15 [1,8,13,7,11,0,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428345 : Forces 13 101 15 [1,8,13,7,11,14,6,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step428346 : Forces 13 101 15 [1,8,13,7,11,0,6,4,14,12,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step394340 : Forces 13 101 14 [1,8,13,7,11,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428345⟩, True.intro⟩, True.intro⟩, step428346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428347 : Forces 13 101 15 [1,8,0,7,11,13,6,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428348 : Forces 13 101 15 [1,8,14,7,11,13,6,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step428349 : Forces 13 101 15 [1,8,0,7,11,13,6,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step394341 : Forces 13 101 14 [1,8,0,7,11,13,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394342 : Forces 13 101 14 [1,8,0,7,11,0,6,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328725 : Forces 13 101 13 [1,8,0,7,11,0,6,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step394339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394340⟩, True.intro⟩, True.intro⟩, step394341⟩, True.intro⟩, True.intro⟩, step394342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233653 : Forces 13 101 12 [1,8,0,7,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328722⟩, True.intro⟩, True.intro⟩, step328723⟩, True.intro⟩, True.intro⟩, step328724⟩, step328725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328726 : Forces 13 101 13 [1,8,0,7,0,11,6,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step328727 : Forces 13 101 13 [1,8,12,7,0,11,6,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step394343 : Forces 13 101 14 [1,8,0,7,12,11,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step394344 : Forces 13 101 14 [1,8,13,7,12,11,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step394345 : Forces 13 101 14 [1,8,0,7,12,11,6,4,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step428350 : Forces 13 101 15 [1,8,0,7,12,11,6,4,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428351 : Forces 13 101 15 [1,8,14,7,12,11,6,4,0,13,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step428352 : Forces 13 101 15 [1,8,0,7,12,11,6,4,14,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step394346 : Forces 13 101 14 [1,8,0,7,12,11,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step428350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328728 : Forces 13 101 13 [1,8,0,7,12,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394345⟩, step394346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394347 : Forces 13 101 14 [1,8,0,7,0,11,6,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394348 : Forces 13 101 14 [1,8,13,7,0,11,6,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step428353 : Forces 13 101 15 [1,8,0,7,13,11,6,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428354 : Forces 13 101 15 [1,8,14,7,13,11,6,4,12,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step428355 : Forces 13 101 15 [1,8,0,7,13,11,6,4,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step394349 : Forces 13 101 14 [1,8,0,7,13,11,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394350 : Forces 13 101 14 [1,8,0,7,0,11,6,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328729 : Forces 13 101 13 [1,8,0,7,0,11,6,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394348⟩, True.intro⟩, step394349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328730 : Forces 13 101 13 [1,8,0,7,0,11,6,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233654 : Forces 13 101 12 [1,8,0,7,0,11,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328727⟩, True.intro⟩, step328728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328729⟩, step328730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328731 : Forces 13 101 13 [1,8,0,7,0,0,6,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step328732 : Forces 13 101 13 [1,8,12,7,0,0,6,4,11,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step328733 : Forces 13 101 13 [1,8,0,7,12,0,6,4,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step394351 : Forces 13 101 14 [1,8,0,7,0,12,6,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394352 : Forces 13 101 14 [1,8,13,7,0,12,6,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step394353 : Forces 13 101 14 [1,8,0,7,13,12,6,4,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step394354 : Forces 13 101 14 [1,8,0,7,0,12,6,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328734 : Forces 13 101 13 [1,8,0,7,0,12,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394352⟩, True.intro⟩, step394353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328735 : Forces 13 101 13 [1,8,0,7,0,0,6,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233655 : Forces 13 101 12 [1,8,0,7,0,0,6,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328732⟩, True.intro⟩, step328733⟩, step328734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328736 : Forces 13 101 13 [1,8,0,7,0,0,6,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step394355 : Forces 13 101 14 [1,8,12,7,0,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step394356 : Forces 13 101 14 [1,8,12,7,13,0,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step394357 : Forces 13 101 14 [1,8,12,7,0,13,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step394358 : Forces 13 101 14 [1,8,12,7,0,0,6,4,13,11,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step328737 : Forces 13 101 13 [1,8,12,7,0,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394356⟩, step394357⟩, True.intro⟩, True.intro⟩, step394358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394359 : Forces 13 101 14 [1,8,0,7,12,0,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step443013 : Forces 13 101 16 [1,8,13,7,12,0,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step443014 : Forces 13 101 16 [1,8,13,7,12,15,6,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step443015 : Forces 13 101 16 [1,8,13,7,12,0,6,4,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step428356 : Forces 13 101 15 [1,8,13,7,12,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443014⟩, True.intro⟩, True.intro⟩, step443015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394360 : Forces 13 101 14 [1,8,13,7,12,0,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428356
  decide +kernel

theorem step394361 : Forces 13 101 14 [1,8,0,7,12,13,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step394362 : Forces 13 101 14 [1,8,0,7,12,0,6,4,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step328738 : Forces 13 101 13 [1,8,0,7,12,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394360⟩, True.intro⟩, True.intro⟩, step394361⟩, True.intro⟩, True.intro⟩, step394362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394363 : Forces 13 101 14 [1,8,0,7,0,12,6,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step394364 : Forces 13 101 14 [1,8,13,7,0,12,6,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step443016 : Forces 13 101 16 [1,8,0,7,13,12,6,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443017 : Forces 13 101 16 [1,8,15,7,13,12,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step443018 : Forces 13 101 16 [1,8,0,7,13,12,6,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step428357 : Forces 13 101 15 [1,8,0,7,13,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step443016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394365 : Forces 13 101 14 [1,8,0,7,13,12,6,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428357
  decide +kernel

theorem step394366 : Forces 13 101 14 [1,8,0,7,0,12,6,4,13,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step328739 : Forces 13 101 13 [1,8,0,7,0,12,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394364⟩, True.intro⟩, step394365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328740 : Forces 13 101 13 [1,8,0,7,0,0,6,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233656 : Forces 13 101 12 [1,8,0,7,0,0,6,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328737⟩, True.intro⟩, step328738⟩, step328739⟩, True.intro⟩, True.intro⟩, step328740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152816 : Forces 13 101 11 [1,8,0,7,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233652⟩, True.intro⟩, step233653⟩, step233654⟩, True.intro⟩, True.intro⟩, step233655⟩, step233656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89899 : Forces 13 101 10 [1,8,0,7,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152816
  decide +kernel

theorem step43226 : Forces 13 101 9 [1,8,0,7,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89899
  decide +kernel

theorem step89900 : Forces 13 101 10 [1,0,8,7,0,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89901 : Forces 13 101 10 [1,9,8,7,0,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233657 : Forces 13 101 12 [1,0,8,7,9,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394367 : Forces 13 101 14 [1,11,8,7,9,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394368 : Forces 13 101 14 [1,11,8,7,9,13,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394369 : Forces 13 101 14 [1,11,8,7,9,0,6,4,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step394370 : Forces 13 101 14 [1,11,8,7,9,0,6,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step328741 : Forces 13 101 13 [1,11,8,7,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394368⟩, True.intro⟩, True.intro⟩, step394369⟩, step394370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233658 : Forces 13 101 12 [1,11,8,7,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328741
  decide +kernel

theorem step233659 : Forces 13 101 12 [1,0,8,7,9,11,6,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step233660 : Forces 13 101 12 [1,0,8,7,9,0,6,4,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step233661 : Forces 13 101 12 [1,0,8,7,9,0,6,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152817 : Forces 13 101 11 [1,0,8,7,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233659⟩, True.intro⟩, True.intro⟩, step233660⟩, step233661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89902 : Forces 13 101 10 [1,0,8,7,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152817
  decide +kernel

theorem step89903 : Forces 13 101 10 [1,0,8,7,0,9,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89904 : Forces 13 101 10 [1,0,8,7,0,0,6,4,9,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89905 : Forces 13 101 10 [1,0,8,7,0,0,6,4,0,9,3,2] [] Required := by
  refine priced 10004 [(690,p 0xc98940c49c9a2414818a3162882),(517,p 0x992940f14a50e1882),(172,p 0xf14a50a1082),(1035,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step43227 : Forces 13 101 9 [1,0,8,7,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89901⟩, True.intro⟩, True.intro⟩, step89902⟩, step89903⟩, True.intro⟩, True.intro⟩, step89904⟩, step89905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89906 : Forces 13 101 10 [1,0,0,7,8,0,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step89907 : Forces 13 101 10 [1,9,0,7,8,0,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233662 : Forces 13 101 12 [1,0,9,7,8,0,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step394371 : Forces 13 101 14 [1,11,9,7,8,0,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step394372 : Forces 13 101 14 [1,11,9,7,8,13,6,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step394373 : Forces 13 101 14 [1,11,9,7,8,0,6,4,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step394374 : Forces 13 101 14 [1,11,9,7,8,0,6,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step328742 : Forces 13 101 13 [1,11,9,7,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394372⟩, True.intro⟩, True.intro⟩, step394373⟩, step394374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233663 : Forces 13 101 12 [1,11,9,7,8,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328742
  decide +kernel

theorem step233664 : Forces 13 101 12 [1,0,9,7,8,11,6,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step233665 : Forces 13 101 12 [1,0,9,7,8,0,6,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233666 : Forces 13 101 12 [1,0,9,7,8,0,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152818 : Forces 13 101 11 [1,0,9,7,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233664⟩, True.intro⟩, True.intro⟩, step233665⟩, step233666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89908 : Forces 13 101 10 [1,0,9,7,8,0,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152818
  decide +kernel

theorem step89909 : Forces 13 101 10 [1,0,0,7,8,9,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step89910 : Forces 13 101 10 [1,0,0,7,8,0,6,4,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89911 : Forces 13 101 10 [1,0,0,7,8,0,6,4,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step43228 : Forces 13 101 9 [1,0,0,7,8,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89907⟩, step89908⟩, True.intro⟩, True.intro⟩, step89909⟩, True.intro⟩, True.intro⟩, step89910⟩, step89911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89912 : Forces 13 101 10 [1,0,0,7,0,8,6,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89913 : Forces 13 101 10 [1,9,0,7,0,8,6,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step233667 : Forces 13 101 12 [1,0,9,7,0,8,6,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step394375 : Forces 13 101 14 [1,11,9,7,0,8,6,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step394376 : Forces 13 101 14 [1,11,9,7,13,8,6,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step443019 : Forces 13 101 16 [1,11,9,7,0,8,6,4,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443020 : Forces 13 101 16 [1,11,9,7,15,8,6,4,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step443021 : Forces 13 101 16 [1,11,9,7,0,8,6,4,13,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step428358 : Forces 13 101 15 [1,11,9,7,0,8,6,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step443019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394377 : Forces 13 101 14 [1,11,9,7,0,8,6,4,13,0,3,2] [] Required := by
  refine advance 5 7 ?_ step428358
  decide +kernel

theorem step394378 : Forces 13 101 14 [1,11,9,7,0,8,6,4,0,13,3,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step328743 : Forces 13 101 13 [1,11,9,7,0,8,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394377⟩, step394378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233668 : Forces 13 101 12 [1,11,9,7,0,8,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328743
  decide +kernel

theorem step233669 : Forces 13 101 12 [1,0,9,7,11,8,6,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step233670 : Forces 13 101 12 [1,0,9,7,0,8,6,4,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step233671 : Forces 13 101 12 [1,0,9,7,0,8,6,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152819 : Forces 13 101 11 [1,0,9,7,0,8,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233668⟩, True.intro⟩, True.intro⟩, step233669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233670⟩, step233671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89914 : Forces 13 101 10 [1,0,9,7,0,8,6,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step152819
  decide +kernel

theorem step89915 : Forces 13 101 10 [1,0,0,7,9,8,6,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89916 : Forces 13 101 10 [1,0,0,7,0,8,6,4,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89917 : Forces 13 101 10 [1,0,0,7,0,8,6,4,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43229 : Forces 13 101 9 [1,0,0,7,0,8,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89913⟩, step89914⟩, True.intro⟩, step89915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89916⟩, step89917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43230 : Forces 13 101 9 [1,0,0,7,0,0,6,4,8,0,3,2] [] Required := by
  refine priced 10000 [(638,p 0x326292314818a3934c82906962882),(213,p 0x326292314816a3934472905922082),(213,p 0x731838a1082),(1596,p 0x38a1082)] ?_
  decide +kernel

theorem step43231 : Forces 13 101 9 [1,0,0,7,0,0,6,4,0,8,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(193,p 0x3c529438a1082),(576,p 0x34529438a1082),(577,p 0x631838a1082),(577,p 0x38a1082)] ?_
  decide +kernel

theorem step19337 : Forces 13 101 8 [1,0,0,7,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43226⟩, step43227⟩, True.intro⟩, step43228⟩, step43229⟩, True.intro⟩, True.intro⟩, step43230⟩, step43231⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
