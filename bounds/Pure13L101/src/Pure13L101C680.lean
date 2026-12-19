import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30807 : Forces 13 101 9 [1,0,0,0,4,0,7,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step119990 : Forces 13 101 11 [1,8,0,0,4,0,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190987 : Forces 13 101 12 [1,8,10,0,4,0,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step278914 : Forces 13 101 13 [1,8,10,11,4,0,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278915 : Forces 13 101 13 [1,8,10,11,4,12,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step278916 : Forces 13 101 13 [1,8,10,11,4,0,7,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step445633 : Forces 13 101 17 [1,8,10,11,4,0,7,6,0,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445634 : Forces 13 101 17 [1,8,10,11,4,16,7,6,0,12,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step445635 : Forces 13 101 17 [1,8,10,11,4,0,7,6,16,12,2,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step435397 : Forces 13 101 16 [1,8,10,11,4,0,7,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step445633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445634⟩, True.intro⟩, True.intro⟩, step445635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411136 : Forces 13 101 15 [1,8,10,11,4,0,7,6,0,12,2,3] [] Required := by
  refine advance 3 5 ?_ step435397
  decide +kernel

theorem step363028 : Forces 13 101 14 [1,8,10,11,4,0,7,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411136
  decide +kernel

theorem step278917 : Forces 13 101 13 [1,8,10,11,4,0,7,6,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step363028
  decide +kernel

theorem step190988 : Forces 13 101 12 [1,8,10,11,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278915⟩, True.intro⟩, True.intro⟩, step278916⟩, step278917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190989 : Forces 13 101 12 [1,8,10,0,4,11,7,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step278918 : Forces 13 101 13 [1,8,10,0,4,0,7,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step411137 : Forces 13 101 15 [1,8,10,12,4,0,7,6,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step411138 : Forces 13 101 15 [1,8,10,12,4,14,7,6,11,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step411139 : Forces 13 101 15 [1,8,10,12,4,0,7,6,11,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363029 : Forces 13 101 14 [1,8,10,12,4,0,7,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step411137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278919 : Forces 13 101 13 [1,8,10,12,4,0,7,6,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step363029
  decide +kernel

theorem step278920 : Forces 13 101 13 [1,8,10,0,4,12,7,6,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step278921 : Forces 13 101 13 [1,8,10,0,4,0,7,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190990 : Forces 13 101 12 [1,8,10,0,4,0,7,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step278918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278919⟩, True.intro⟩, step278920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190991 : Forces 13 101 12 [1,8,10,0,4,0,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119991 : Forces 13 101 11 [1,8,10,0,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190988⟩, True.intro⟩, step190989⟩, True.intro⟩, True.intro⟩, step190990⟩, step190991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190992 : Forces 13 101 12 [1,8,0,10,4,0,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278922 : Forces 13 101 13 [1,8,11,10,4,0,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278923 : Forces 13 101 13 [1,8,11,10,4,12,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step278924 : Forces 13 101 13 [1,8,11,10,4,0,7,6,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step278925 : Forces 13 101 13 [1,8,11,10,4,0,7,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190993 : Forces 13 101 12 [1,8,11,10,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278923⟩, True.intro⟩, True.intro⟩, step278924⟩, step278925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190994 : Forces 13 101 12 [1,8,0,10,4,11,7,6,0,0,2,3] [] Required := by
  refine priced 9999 [(645,p 0x65931281893894984a4a3c618830c2),(215,p 0xca64a502c318818c2),(538,p 0x6494a418c6)] ?_
  decide +kernel

theorem step190995 : Forces 13 101 12 [1,8,0,10,4,0,7,6,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step190996 : Forces 13 101 12 [1,8,0,10,4,0,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119992 : Forces 13 101 11 [1,8,0,10,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190993⟩, True.intro⟩, True.intro⟩, step190994⟩, True.intro⟩, True.intro⟩, step190995⟩, step190996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190997 : Forces 13 101 12 [1,8,0,0,4,10,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190998 : Forces 13 101 12 [1,8,11,0,4,10,7,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step190999 : Forces 13 101 12 [1,8,0,11,4,10,7,6,0,0,2,3] [] Required := by
  refine priced 9999 [(645,p 0x65931281893894984a4a3c618830c2),(215,p 0xca64a502c318818c2),(538,p 0x6494a418c6)] ?_
  decide +kernel

theorem step191000 : Forces 13 101 12 [1,8,0,0,4,10,7,6,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step191001 : Forces 13 101 12 [1,8,0,0,4,10,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119993 : Forces 13 101 11 [1,8,0,0,4,10,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190998⟩, step190999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191000⟩, step191001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119994 : Forces 13 101 11 [1,8,0,0,4,0,7,6,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step191002 : Forces 13 101 12 [1,8,0,0,4,0,7,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step411140 : Forces 13 101 15 [1,8,11,0,4,0,7,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step445636 : Forces 13 101 17 [1,8,11,14,4,0,7,6,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445637 : Forces 13 101 17 [1,8,11,14,4,16,7,6,0,10,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step445638 : Forces 13 101 17 [1,8,11,14,4,0,7,6,16,10,2,3] [] Required := by
  refine collision 1 5 7 12 37 ?_
  decide +kernel

theorem step435398 : Forces 13 101 16 [1,8,11,14,4,0,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step445636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445637⟩, True.intro⟩, True.intro⟩, step445638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411141 : Forces 13 101 15 [1,8,11,14,4,0,7,6,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435398
  decide +kernel

theorem step445639 : Forces 13 101 17 [1,8,11,0,4,14,7,6,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445640 : Forces 13 101 17 [1,8,11,16,4,14,7,6,0,10,2,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step445641 : Forces 13 101 17 [1,8,11,0,4,14,7,6,16,10,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step435399 : Forces 13 101 16 [1,8,11,0,4,14,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step445639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411142 : Forces 13 101 15 [1,8,11,0,4,14,7,6,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435399
  decide +kernel

theorem step411143 : Forces 13 101 15 [1,8,11,0,4,0,7,6,14,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363030 : Forces 13 101 14 [1,8,11,0,4,0,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step411140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411141⟩, True.intro⟩, step411142⟩, True.intro⟩, True.intro⟩, step411143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278926 : Forces 13 101 13 [1,8,11,0,4,0,7,6,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step363030
  decide +kernel

theorem step191003 : Forces 13 101 12 [1,8,11,0,4,0,7,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step278926
  decide +kernel

theorem step191004 : Forces 13 101 12 [1,8,0,11,4,0,7,6,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step191005 : Forces 13 101 12 [1,8,0,0,4,11,7,6,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191006 : Forces 13 101 12 [1,8,0,0,4,0,7,6,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step119995 : Forces 13 101 11 [1,8,0,0,4,0,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step191002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191003⟩, step191004⟩, True.intro⟩, step191005⟩, True.intro⟩, True.intro⟩, step191006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65239 : Forces 13 101 10 [1,8,0,0,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119991⟩, step119992⟩, True.intro⟩, step119993⟩, True.intro⟩, True.intro⟩, step119994⟩, step119995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30808 : Forces 13 101 9 [1,8,0,0,4,0,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65239
  decide +kernel

theorem step65240 : Forces 13 101 10 [1,0,8,0,4,0,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step191007 : Forces 13 101 12 [1,9,8,0,4,0,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step278927 : Forces 13 101 13 [1,9,8,11,4,0,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278928 : Forces 13 101 13 [1,9,8,11,4,12,7,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step278929 : Forces 13 101 13 [1,9,8,11,4,0,7,6,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278930 : Forces 13 101 13 [1,9,8,11,4,0,7,6,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191008 : Forces 13 101 12 [1,9,8,11,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step278927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278928⟩, True.intro⟩, True.intro⟩, step278929⟩, step278930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191009 : Forces 13 101 12 [1,9,8,0,4,11,7,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step191010 : Forces 13 101 12 [1,9,8,0,4,0,7,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step191011 : Forces 13 101 12 [1,9,8,0,4,0,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119996 : Forces 13 101 11 [1,9,8,0,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step191007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191008⟩, True.intro⟩, step191009⟩, True.intro⟩, True.intro⟩, step191010⟩, step191011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65241 : Forces 13 101 10 [1,9,8,0,4,0,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119996
  decide +kernel

theorem step65242 : Forces 13 101 10 [1,0,8,9,4,0,7,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step65243 : Forces 13 101 10 [1,0,8,0,4,9,7,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step65244 : Forces 13 101 10 [1,0,8,0,4,0,7,6,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step119997 : Forces 13 101 11 [1,0,8,0,4,0,7,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step119998 : Forces 13 101 11 [1,10,8,0,4,0,7,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119999 : Forces 13 101 11 [1,0,8,10,4,0,7,6,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step120000 : Forces 13 101 11 [1,0,8,0,4,10,7,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120001 : Forces 13 101 11 [1,0,8,0,4,0,7,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step65245 : Forces 13 101 10 [1,0,8,0,4,0,7,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step119997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119998⟩, True.intro⟩, step119999⟩, True.intro⟩, step120000⟩, True.intro⟩, True.intro⟩, step120001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30809 : Forces 13 101 9 [1,0,8,0,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65241⟩, True.intro⟩, step65242⟩, True.intro⟩, step65243⟩, True.intro⟩, True.intro⟩, step65244⟩, step65245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30810 : Forces 13 101 9 [1,0,0,8,4,0,7,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step30811 : Forces 13 101 9 [1,0,0,0,4,8,7,6,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30812 : Forces 13 101 9 [1,0,0,0,4,0,7,6,8,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30813 : Forces 13 101 9 [1,0,0,0,4,0,7,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14084 : Forces 13 101 8 [1,0,0,0,4,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30808⟩, step30809⟩, step30810⟩, True.intro⟩, step30811⟩, True.intro⟩, True.intro⟩, step30812⟩, step30813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30814 : Forces 13 101 9 [1,0,0,0,4,0,0,6,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step120002 : Forces 13 101 11 [1,8,0,0,4,0,0,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step191012 : Forces 13 101 12 [1,8,10,0,4,0,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step191013 : Forces 13 101 12 [1,8,10,11,4,0,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step278931 : Forces 13 101 13 [1,8,10,0,4,11,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278932 : Forces 13 101 13 [1,8,10,12,4,11,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278933 : Forces 13 101 13 [1,8,10,0,4,11,12,6,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step278934 : Forces 13 101 13 [1,8,10,0,4,11,0,6,7,12,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step191014 : Forces 13 101 12 [1,8,10,0,4,11,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step278931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278932⟩, True.intro⟩, True.intro⟩, step278933⟩, True.intro⟩, True.intro⟩, step278934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191015 : Forces 13 101 12 [1,8,10,0,4,0,11,6,7,0,2,3] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520628e4c931478c41852082902),(1,p 0x64c52462904c931478c41852082902)] ?_
  decide +kernel

theorem step191016 : Forces 13 101 12 [1,8,10,0,4,0,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120003 : Forces 13 101 11 [1,8,10,0,4,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step191012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191013⟩, True.intro⟩, step191014⟩, step191015⟩, True.intro⟩, True.intro⟩, step191016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120004 : Forces 13 101 11 [1,8,0,10,4,0,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step191017 : Forces 13 101 12 [1,8,0,0,4,10,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278935 : Forces 13 101 13 [1,8,11,0,4,10,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278936 : Forces 13 101 13 [1,8,11,12,4,10,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278937 : Forces 13 101 13 [1,8,11,0,4,10,12,6,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step278938 : Forces 13 101 13 [1,8,11,0,4,10,0,6,7,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191018 : Forces 13 101 12 [1,8,11,0,4,10,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step278935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278936⟩, True.intro⟩, True.intro⟩, step278937⟩, True.intro⟩, True.intro⟩, step278938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191019 : Forces 13 101 12 [1,8,0,11,4,10,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step191020 : Forces 13 101 12 [1,8,0,0,4,10,11,6,7,0,2,3] [] Required := by
  refine priced 21 [(1,p 0x326292314818a38f34518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step191021 : Forces 13 101 12 [1,8,0,0,4,10,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120005 : Forces 13 101 11 [1,8,0,0,4,10,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step191017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191018⟩, step191019⟩, True.intro⟩, True.intro⟩, step191020⟩, True.intro⟩, True.intro⟩, step191021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120006 : Forces 13 101 11 [1,8,0,0,4,0,10,6,7,0,2,3] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c992628f34518828c2),(222,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step120007 : Forces 13 101 11 [1,8,0,0,4,0,0,6,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step65246 : Forces 13 101 10 [1,8,0,0,4,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step120002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120003⟩, step120004⟩, True.intro⟩, step120005⟩, step120006⟩, True.intro⟩, True.intro⟩, step120007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30815 : Forces 13 101 9 [1,8,0,0,4,0,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65246
  decide +kernel

theorem step30816 : Forces 13 101 9 [1,0,8,0,4,0,0,6,7,0,2,3] [] Required := by
  refine priced 51 [(1,p 0x32629231482e992628f1883162882),(2,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step30817 : Forces 13 101 9 [1,0,0,8,4,0,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30818 : Forces 13 101 9 [1,0,0,0,4,8,0,6,7,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30819 : Forces 13 101 9 [1,0,0,0,4,0,8,6,7,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30820 : Forces 13 101 9 [1,0,0,0,4,0,0,6,7,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14085 : Forces 13 101 8 [1,0,0,0,4,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step30814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30815⟩, step30816⟩, step30817⟩, True.intro⟩, step30818⟩, step30819⟩, True.intro⟩, True.intro⟩, step30820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30821 : Forces 13 101 9 [1,0,0,0,4,0,0,6,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step30822 : Forces 13 101 9 [1,8,0,0,4,0,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step120008 : Forces 13 101 11 [1,0,8,0,4,0,0,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step120009 : Forces 13 101 11 [1,10,8,0,4,0,0,6,0,7,2,3] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc98941344831468a41852082902),(2105,p 0x1e318c)] ?_
  decide +kernel

theorem step120010 : Forces 13 101 11 [1,0,8,10,4,0,0,6,0,7,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step191022 : Forces 13 101 12 [1,0,8,0,4,10,0,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step191023 : Forces 13 101 12 [1,11,8,0,4,10,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step191024 : Forces 13 101 12 [1,0,8,11,4,10,0,6,0,7,2,3] [] Required := by
  refine priced 10002 [(373,p 0x32625054939841ca1ce4162882),(75,p 0x3262504c939841ca1ce4162882),(74,p 0x3262504c839841ca1ce4162882),(299,p 0x1931282641cc20e5162882),(75,p 0x1929282241cc20e5161882),(149,p 0x1525282239cc1ce50e1882),(373,p 0x29292239cc1ce50e1882),(149,p 0x12948f1ce60e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step363031 : Forces 13 101 14 [1,0,8,0,4,10,11,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step363032 : Forces 13 101 14 [1,13,8,0,4,10,11,6,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step363033 : Forces 13 101 14 [1,0,8,13,4,10,11,6,0,7,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step363034 : Forces 13 101 14 [1,0,8,0,4,10,11,6,13,7,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step278939 : Forces 13 101 13 [1,0,8,0,4,10,11,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step363031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363032⟩, True.intro⟩, step363033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191025 : Forces 13 101 12 [1,0,8,0,4,10,11,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step278939
  decide +kernel

theorem step191026 : Forces 13 101 12 [1,0,8,0,4,10,0,6,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step120011 : Forces 13 101 11 [1,0,8,0,4,10,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step191022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191023⟩, True.intro⟩, step191024⟩, True.intro⟩, True.intro⟩, step191025⟩, True.intro⟩, step191026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191027 : Forces 13 101 12 [1,0,8,0,4,0,10,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step191028 : Forces 13 101 12 [1,11,8,0,4,0,10,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step191029 : Forces 13 101 12 [1,0,8,11,4,0,10,6,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step363035 : Forces 13 101 14 [1,0,8,0,4,11,10,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step363036 : Forces 13 101 14 [1,13,8,0,4,11,10,6,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step363037 : Forces 13 101 14 [1,0,8,13,4,11,10,6,0,7,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step363038 : Forces 13 101 14 [1,0,8,0,4,11,10,6,13,7,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step278940 : Forces 13 101 13 [1,0,8,0,4,11,10,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step363035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363036⟩, True.intro⟩, step363037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191030 : Forces 13 101 12 [1,0,8,0,4,11,10,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step278940
  decide +kernel

theorem step191031 : Forces 13 101 12 [1,0,8,0,4,0,10,6,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step120012 : Forces 13 101 11 [1,0,8,0,4,0,10,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step191027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191028⟩, True.intro⟩, step191029⟩, True.intro⟩, step191030⟩, True.intro⟩, True.intro⟩, step191031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120013 : Forces 13 101 11 [1,0,8,0,4,0,0,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step65247 : Forces 13 101 10 [1,0,8,0,4,0,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step120008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120009⟩, True.intro⟩, step120010⟩, True.intro⟩, step120011⟩, step120012⟩, True.intro⟩, step120013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30823 : Forces 13 101 9 [1,0,8,0,4,0,0,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65247
  decide +kernel

theorem step30824 : Forces 13 101 9 [1,0,0,8,4,0,0,6,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step30825 : Forces 13 101 9 [1,0,0,0,4,8,0,6,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step30826 : Forces 13 101 9 [1,0,0,0,4,0,8,6,0,7,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939320c51e6962882),(715,p 0x12948d18c51238a1082),(1428,p 0x18c61238a1082),(714,p 0x18c6)] ?_
  decide +kernel

theorem step30827 : Forces 13 101 9 [1,0,0,0,4,0,0,6,8,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step14086 : Forces 13 101 8 [1,0,0,0,4,0,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step30821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30822⟩, step30823⟩, step30824⟩, True.intro⟩, step30825⟩, step30826⟩, True.intro⟩, step30827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14087 : Forces 13 101 8 [1,0,0,0,4,0,0,0,6,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
