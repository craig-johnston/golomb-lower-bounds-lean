import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step127400 : Forces 13 101 11 [1,3,0,0,8,0,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201524 : Forces 13 101 12 [1,3,10,0,8,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step292070 : Forces 13 101 13 [1,3,10,11,8,0,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292071 : Forces 13 101 13 [1,3,10,11,8,12,5,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step436765 : Forces 13 101 16 [1,3,10,11,8,0,5,12,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436766 : Forces 13 101 16 [1,3,10,11,8,15,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step436767 : Forces 13 101 16 [1,3,10,11,8,0,5,12,6,15,7,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step415059 : Forces 13 101 15 [1,3,10,11,8,0,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step436765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370884 : Forces 13 101 14 [1,3,10,11,8,0,5,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step415059
  decide +kernel

theorem step292072 : Forces 13 101 13 [1,3,10,11,8,0,5,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step370884
  decide +kernel

theorem step292073 : Forces 13 101 13 [1,3,10,11,8,0,5,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step201525 : Forces 13 101 12 [1,3,10,11,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292071⟩, True.intro⟩, step292072⟩, True.intro⟩, step292073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292074 : Forces 13 101 13 [1,3,10,0,8,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step436768 : Forces 13 101 16 [1,3,10,12,8,11,5,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436769 : Forces 13 101 16 [1,3,10,12,8,11,5,15,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step436770 : Forces 13 101 16 [1,3,10,12,8,11,5,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step415060 : Forces 13 101 15 [1,3,10,12,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step436768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436769⟩, True.intro⟩, step436770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370885 : Forces 13 101 14 [1,3,10,12,8,11,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step415060
  decide +kernel

theorem step292075 : Forces 13 101 13 [1,3,10,12,8,11,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step370885
  decide +kernel

theorem step436771 : Forces 13 101 16 [1,3,10,0,8,11,5,12,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436772 : Forces 13 101 16 [1,3,10,15,8,11,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step436773 : Forces 13 101 16 [1,3,10,0,8,11,5,12,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step415061 : Forces 13 101 15 [1,3,10,0,8,11,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step436771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370886 : Forces 13 101 14 [1,3,10,0,8,11,5,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step415061
  decide +kernel

theorem step292076 : Forces 13 101 13 [1,3,10,0,8,11,5,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step370886
  decide +kernel

theorem step292077 : Forces 13 101 13 [1,3,10,0,8,11,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step201526 : Forces 13 101 12 [1,3,10,0,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292076⟩, True.intro⟩, step292077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292078 : Forces 13 101 13 [1,3,10,0,8,0,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step292079 : Forces 13 101 13 [1,3,10,12,8,0,5,11,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step292080 : Forces 13 101 13 [1,3,10,0,8,12,5,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step292081 : Forces 13 101 13 [1,3,10,0,8,0,5,11,6,12,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x3c731458841842082102),(1666,p 0x73182108)] ?_
  decide +kernel

theorem step201527 : Forces 13 101 12 [1,3,10,0,8,0,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292079⟩, True.intro⟩, step292080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292082 : Forces 13 101 13 [1,3,10,0,8,0,5,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step292083 : Forces 13 101 13 [1,3,10,12,8,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step292084 : Forces 13 101 13 [1,3,10,0,8,12,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step292085 : Forces 13 101 13 [1,3,10,0,8,0,5,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step201528 : Forces 13 101 12 [1,3,10,0,8,0,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step292082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292083⟩, True.intro⟩, step292084⟩, True.intro⟩, step292085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127401 : Forces 13 101 11 [1,3,10,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201525⟩, True.intro⟩, step201526⟩, True.intro⟩, step201527⟩, True.intro⟩, step201528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201529 : Forces 13 101 12 [1,3,0,10,8,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292086 : Forces 13 101 13 [1,3,11,10,8,0,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292087 : Forces 13 101 13 [1,3,11,10,8,12,5,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step292088 : Forces 13 101 13 [1,3,11,10,8,0,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step292089 : Forces 13 101 13 [1,3,11,10,8,0,5,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step201530 : Forces 13 101 12 [1,3,11,10,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292087⟩, True.intro⟩, step292088⟩, True.intro⟩, step292089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292090 : Forces 13 101 13 [1,3,0,10,8,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292091 : Forces 13 101 13 [1,3,12,10,8,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292092 : Forces 13 101 13 [1,3,0,10,8,11,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step292093 : Forces 13 101 13 [1,3,0,10,8,11,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step201531 : Forces 13 101 12 [1,3,0,10,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292092⟩, True.intro⟩, step292093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292094 : Forces 13 101 13 [1,3,0,10,8,0,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292095 : Forces 13 101 13 [1,3,12,10,8,0,5,11,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step292096 : Forces 13 101 13 [1,3,0,10,8,12,5,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step292097 : Forces 13 101 13 [1,3,0,10,8,0,5,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201532 : Forces 13 101 12 [1,3,0,10,8,0,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292095⟩, True.intro⟩, True.intro⟩, step292096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201533 : Forces 13 101 12 [1,3,0,10,8,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step127402 : Forces 13 101 11 [1,3,0,10,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201530⟩, True.intro⟩, True.intro⟩, step201531⟩, True.intro⟩, step201532⟩, True.intro⟩, step201533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201534 : Forces 13 101 12 [1,3,0,0,8,10,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201535 : Forces 13 101 12 [1,3,11,0,8,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292098 : Forces 13 101 13 [1,3,0,11,8,10,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292099 : Forces 13 101 13 [1,3,12,11,8,10,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292100 : Forces 13 101 13 [1,3,0,11,8,10,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step292101 : Forces 13 101 13 [1,3,0,11,8,10,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step201536 : Forces 13 101 12 [1,3,0,11,8,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292100⟩, True.intro⟩, step292101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292102 : Forces 13 101 13 [1,3,0,0,8,10,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292103 : Forces 13 101 13 [1,3,12,0,8,10,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step370887 : Forces 13 101 14 [1,3,0,12,8,10,5,11,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370888 : Forces 13 101 14 [1,3,13,12,8,10,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step370889 : Forces 13 101 14 [1,3,0,12,8,10,5,11,6,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step292104 : Forces 13 101 13 [1,3,0,12,8,10,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step370887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292105 : Forces 13 101 13 [1,3,0,0,8,10,5,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step201537 : Forces 13 101 12 [1,3,0,0,8,10,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292103⟩, step292104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201538 : Forces 13 101 12 [1,3,0,0,8,10,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step127403 : Forces 13 101 11 [1,3,0,0,8,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201535⟩, step201536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201537⟩, True.intro⟩, step201538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201539 : Forces 13 101 12 [1,3,0,0,8,0,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201540 : Forces 13 101 12 [1,3,11,0,8,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292106 : Forces 13 101 13 [1,3,0,11,8,0,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292107 : Forces 13 101 13 [1,3,12,11,8,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370890 : Forces 13 101 14 [1,3,0,11,8,12,5,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370891 : Forces 13 101 14 [1,3,13,11,8,12,5,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370892 : Forces 13 101 14 [1,3,0,11,8,12,5,10,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step292108 : Forces 13 101 13 [1,3,0,11,8,12,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step370890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292109 : Forces 13 101 13 [1,3,0,11,8,0,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201541 : Forces 13 101 12 [1,3,0,11,8,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step292106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292107⟩, True.intro⟩, True.intro⟩, step292108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201542 : Forces 13 101 12 [1,3,0,0,8,11,5,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step201543 : Forces 13 101 12 [1,3,0,0,8,0,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127404 : Forces 13 101 11 [1,3,0,0,8,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step201539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201540⟩, step201541⟩, True.intro⟩, step201542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201544 : Forces 13 101 12 [1,3,0,0,8,0,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201545 : Forces 13 101 12 [1,3,11,0,8,0,5,0,6,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step201546 : Forces 13 101 12 [1,3,0,11,8,0,5,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step201547 : Forces 13 101 12 [1,3,0,0,8,11,5,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step201548 : Forces 13 101 12 [1,3,0,0,8,0,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127405 : Forces 13 101 11 [1,3,0,0,8,0,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step201544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201545⟩, step201546⟩, True.intro⟩, step201547⟩, True.intro⟩, step201548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70071 : Forces 13 101 10 [1,3,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step127400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127401⟩, step127402⟩, True.intro⟩, step127403⟩, True.intro⟩, step127404⟩, True.intro⟩, step127405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32717 : Forces 13 101 9 [1,3,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70071
  decide +kernel

theorem step127406 : Forces 13 101 11 [1,3,0,0,0,8,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127407 : Forces 13 101 11 [1,3,10,0,0,8,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step201549 : Forces 13 101 12 [1,3,0,10,0,8,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step292110 : Forces 13 101 13 [1,3,11,10,0,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step292111 : Forces 13 101 13 [1,3,11,10,12,8,5,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step292112 : Forces 13 101 13 [1,3,11,10,0,8,5,12,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step292113 : Forces 13 101 13 [1,3,11,10,0,8,5,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step201550 : Forces 13 101 12 [1,3,11,10,0,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292111⟩, True.intro⟩, True.intro⟩, step292112⟩, True.intro⟩, step292113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292114 : Forces 13 101 13 [1,3,0,10,11,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step415062 : Forces 13 101 15 [1,3,12,10,11,8,5,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step415063 : Forces 13 101 15 [1,3,12,10,11,8,5,14,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step415064 : Forces 13 101 15 [1,3,12,10,11,8,5,0,6,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step370893 : Forces 13 101 14 [1,3,12,10,11,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step415062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415063⟩, True.intro⟩, step415064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292115 : Forces 13 101 13 [1,3,12,10,11,8,5,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370893
  decide +kernel

theorem step415065 : Forces 13 101 15 [1,3,0,10,11,8,5,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415066 : Forces 13 101 15 [1,3,14,10,11,8,5,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415067 : Forces 13 101 15 [1,3,0,10,11,8,5,12,6,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step370894 : Forces 13 101 14 [1,3,0,10,11,8,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step415065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292116 : Forces 13 101 13 [1,3,0,10,11,8,5,12,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370894
  decide +kernel

theorem step292117 : Forces 13 101 13 [1,3,0,10,11,8,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step201551 : Forces 13 101 12 [1,3,0,10,11,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292116⟩, True.intro⟩, step292117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292118 : Forces 13 101 13 [1,3,0,10,0,8,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292119 : Forces 13 101 13 [1,3,12,10,0,8,5,11,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step292120 : Forces 13 101 13 [1,3,0,10,12,8,5,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step292121 : Forces 13 101 13 [1,3,0,10,0,8,5,11,6,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step201552 : Forces 13 101 12 [1,3,0,10,0,8,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292119⟩, True.intro⟩, step292120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292122 : Forces 13 101 13 [1,3,0,10,0,8,5,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292123 : Forces 13 101 13 [1,3,12,10,0,8,5,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step292124 : Forces 13 101 13 [1,3,0,10,12,8,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step292125 : Forces 13 101 13 [1,3,0,10,0,8,5,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step201553 : Forces 13 101 12 [1,3,0,10,0,8,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step292122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292123⟩, True.intro⟩, step292124⟩, True.intro⟩, True.intro⟩, step292125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127408 : Forces 13 101 11 [1,3,0,10,0,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201550⟩, True.intro⟩, step201551⟩, True.intro⟩, True.intro⟩, step201552⟩, True.intro⟩, step201553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201554 : Forces 13 101 12 [1,3,0,0,10,8,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step292126 : Forces 13 101 13 [1,3,11,0,10,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step292127 : Forces 13 101 13 [1,3,11,12,10,8,5,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step292128 : Forces 13 101 13 [1,3,11,0,10,8,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step292129 : Forces 13 101 13 [1,3,11,0,10,8,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step201555 : Forces 13 101 12 [1,3,11,0,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292128⟩, True.intro⟩, step292129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292130 : Forces 13 101 13 [1,3,0,11,10,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292131 : Forces 13 101 13 [1,3,12,11,10,8,5,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step292132 : Forces 13 101 13 [1,3,0,11,10,8,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step292133 : Forces 13 101 13 [1,3,0,11,10,8,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step201556 : Forces 13 101 12 [1,3,0,11,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step292130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292132⟩, True.intro⟩, step292133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292134 : Forces 13 101 13 [1,3,0,0,10,8,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292135 : Forces 13 101 13 [1,3,12,0,10,8,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step292136 : Forces 13 101 13 [1,3,0,12,10,8,5,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step292137 : Forces 13 101 13 [1,3,0,0,10,8,5,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step201557 : Forces 13 101 12 [1,3,0,0,10,8,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step292134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292135⟩, step292136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201558 : Forces 13 101 12 [1,3,0,0,10,8,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step127409 : Forces 13 101 11 [1,3,0,0,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step201554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201555⟩, step201556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201557⟩, True.intro⟩, step201558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201559 : Forces 13 101 12 [1,3,0,0,0,8,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step201560 : Forces 13 101 12 [1,3,11,0,0,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292138 : Forces 13 101 13 [1,3,0,11,0,8,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292139 : Forces 13 101 13 [1,3,12,11,0,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step292140 : Forces 13 101 13 [1,3,0,11,12,8,5,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step292141 : Forces 13 101 13 [1,3,0,11,0,8,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201561 : Forces 13 101 12 [1,3,0,11,0,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step292138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292139⟩, True.intro⟩, step292140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292142 : Forces 13 101 13 [1,3,0,0,11,8,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292143 : Forces 13 101 13 [1,3,12,0,11,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step292144 : Forces 13 101 13 [1,3,0,12,11,8,5,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step292145 : Forces 13 101 13 [1,3,0,0,11,8,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step201562 : Forces 13 101 12 [1,3,0,0,11,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step292142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292143⟩, step292144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201563 : Forces 13 101 12 [1,3,0,0,0,8,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step127410 : Forces 13 101 11 [1,3,0,0,0,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step201559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201560⟩, step201561⟩, step201562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201564 : Forces 13 101 12 [1,3,0,0,0,8,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step201565 : Forces 13 101 12 [1,3,11,0,0,8,5,0,6,10,7,2] [] Required := by
  refine priced 10000 [(385,p 0x2a4a0e25061e68841842082102),(769,p 0x264a0e21061e68841842082102),(384,p 0x264a0e21061e48841842082102),(1539,p 0x21081a2108)] ?_
  decide +kernel

theorem step292146 : Forces 13 101 13 [1,3,0,11,0,8,5,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292147 : Forces 13 101 13 [1,3,12,11,0,8,5,0,6,10,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step292148 : Forces 13 101 13 [1,3,0,11,12,8,5,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step292149 : Forces 13 101 13 [1,3,0,11,0,8,5,12,6,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201566 : Forces 13 101 12 [1,3,0,11,0,8,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step292146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292147⟩, True.intro⟩, step292148⟩, True.intro⟩, True.intro⟩, step292149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201567 : Forces 13 101 12 [1,3,0,0,11,8,5,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step201568 : Forces 13 101 12 [1,3,0,0,0,8,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127411 : Forces 13 101 11 [1,3,0,0,0,8,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step201564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201565⟩, step201566⟩, step201567⟩, True.intro⟩, True.intro⟩, step201568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70072 : Forces 13 101 10 [1,3,0,0,0,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step127406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127407⟩, step127408⟩, step127409⟩, True.intro⟩, True.intro⟩, step127410⟩, True.intro⟩, step127411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32718 : Forces 13 101 9 [1,3,0,0,0,8,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70072
  decide +kernel

theorem step127412 : Forces 13 101 11 [1,3,0,0,0,0,5,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step127413 : Forces 13 101 11 [1,3,10,0,0,0,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step201569 : Forces 13 101 12 [1,3,0,10,0,0,5,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201570 : Forces 13 101 12 [1,3,11,10,0,0,5,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step292150 : Forces 13 101 13 [1,3,0,10,11,0,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step449658 : Forces 13 101 18 [1,3,12,10,11,0,5,8,6,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449659 : Forces 13 101 18 [1,3,12,10,11,17,5,8,6,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step449660 : Forces 13 101 18 [1,3,12,10,11,0,5,8,6,17,7,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step446029 : Forces 13 101 17 [1,3,12,10,11,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step449658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436774 : Forces 13 101 16 [1,3,12,10,11,0,5,8,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446029
  decide +kernel

theorem step415068 : Forces 13 101 15 [1,3,12,10,11,0,5,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step436774
  decide +kernel

theorem step370895 : Forces 13 101 14 [1,3,12,10,11,0,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415068
  decide +kernel

theorem step292151 : Forces 13 101 13 [1,3,12,10,11,0,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370895
  decide +kernel

theorem step436775 : Forces 13 101 16 [1,3,0,10,11,12,5,8,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436776 : Forces 13 101 16 [1,3,15,10,11,12,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436777 : Forces 13 101 16 [1,3,0,10,11,12,5,8,6,15,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step415069 : Forces 13 101 15 [1,3,0,10,11,12,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step436775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370896 : Forces 13 101 14 [1,3,0,10,11,12,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415069
  decide +kernel

theorem step292152 : Forces 13 101 13 [1,3,0,10,11,12,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370896
  decide +kernel

theorem step292153 : Forces 13 101 13 [1,3,0,10,11,0,5,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step201571 : Forces 13 101 12 [1,3,0,10,11,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292151⟩, True.intro⟩, True.intro⟩, step292152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292154 : Forces 13 101 13 [1,3,0,10,0,11,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292155 : Forces 13 101 13 [1,3,12,10,0,11,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step436778 : Forces 13 101 16 [1,3,0,10,12,11,5,8,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436779 : Forces 13 101 16 [1,3,15,10,12,11,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436780 : Forces 13 101 16 [1,3,0,10,12,11,5,8,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step415070 : Forces 13 101 15 [1,3,0,10,12,11,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step436778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370897 : Forces 13 101 14 [1,3,0,10,12,11,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415070
  decide +kernel

theorem step292156 : Forces 13 101 13 [1,3,0,10,12,11,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370897
  decide +kernel

theorem step292157 : Forces 13 101 13 [1,3,0,10,0,11,5,8,6,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step201572 : Forces 13 101 12 [1,3,0,10,0,11,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292155⟩, True.intro⟩, step292156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201573 : Forces 13 101 12 [1,3,0,10,0,0,5,8,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127414 : Forces 13 101 11 [1,3,0,10,0,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step201569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201570⟩, True.intro⟩, step201571⟩, step201572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201574 : Forces 13 101 12 [1,3,0,0,10,0,5,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201575 : Forces 13 101 12 [1,3,11,0,10,0,5,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step292158 : Forces 13 101 13 [1,3,0,11,10,0,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step449661 : Forces 13 101 18 [1,3,12,11,10,0,5,8,6,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449662 : Forces 13 101 18 [1,3,12,11,10,17,5,8,6,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step449663 : Forces 13 101 18 [1,3,12,11,10,0,5,8,6,17,7,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step446030 : Forces 13 101 17 [1,3,12,11,10,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step449661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436781 : Forces 13 101 16 [1,3,12,11,10,0,5,8,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446030
  decide +kernel

theorem step415071 : Forces 13 101 15 [1,3,12,11,10,0,5,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step436781
  decide +kernel

theorem step370898 : Forces 13 101 14 [1,3,12,11,10,0,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415071
  decide +kernel

theorem step292159 : Forces 13 101 13 [1,3,12,11,10,0,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370898
  decide +kernel

theorem step436782 : Forces 13 101 16 [1,3,0,11,10,12,5,8,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436783 : Forces 13 101 16 [1,3,15,11,10,12,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436784 : Forces 13 101 16 [1,3,0,11,10,12,5,8,6,15,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step415072 : Forces 13 101 15 [1,3,0,11,10,12,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step436782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370899 : Forces 13 101 14 [1,3,0,11,10,12,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415072
  decide +kernel

theorem step292160 : Forces 13 101 13 [1,3,0,11,10,12,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370899
  decide +kernel

theorem step292161 : Forces 13 101 13 [1,3,0,11,10,0,5,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step201576 : Forces 13 101 12 [1,3,0,11,10,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292159⟩, True.intro⟩, True.intro⟩, step292160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292162 : Forces 13 101 13 [1,3,0,0,10,11,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292163 : Forces 13 101 13 [1,3,12,0,10,11,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step436785 : Forces 13 101 16 [1,3,0,12,10,11,5,8,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436786 : Forces 13 101 16 [1,3,15,12,10,11,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436787 : Forces 13 101 16 [1,3,0,12,10,11,5,8,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step415073 : Forces 13 101 15 [1,3,0,12,10,11,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step436785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370900 : Forces 13 101 14 [1,3,0,12,10,11,5,8,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step415073
  decide +kernel

theorem step292164 : Forces 13 101 13 [1,3,0,12,10,11,5,8,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370900
  decide +kernel

theorem step292165 : Forces 13 101 13 [1,3,0,0,10,11,5,8,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step201577 : Forces 13 101 12 [1,3,0,0,10,11,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292163⟩, step292164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201578 : Forces 13 101 12 [1,3,0,0,10,0,5,8,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127415 : Forces 13 101 11 [1,3,0,0,10,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step201574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201575⟩, step201576⟩, True.intro⟩, step201577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201579 : Forces 13 101 12 [1,3,0,0,0,10,5,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step201580 : Forces 13 101 12 [1,3,11,0,0,10,5,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step292166 : Forces 13 101 13 [1,3,0,11,0,10,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292167 : Forces 13 101 13 [1,3,12,11,0,10,5,8,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step292168 : Forces 13 101 13 [1,3,0,11,12,10,5,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step292169 : Forces 13 101 13 [1,3,0,11,0,10,5,8,6,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step201581 : Forces 13 101 12 [1,3,0,11,0,10,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292167⟩, True.intro⟩, step292168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292170 : Forces 13 101 13 [1,3,0,0,11,10,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292171 : Forces 13 101 13 [1,3,12,0,11,10,5,8,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292172 : Forces 13 101 13 [1,3,0,12,11,10,5,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step292173 : Forces 13 101 13 [1,3,0,0,11,10,5,8,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step201582 : Forces 13 101 12 [1,3,0,0,11,10,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step292170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292171⟩, step292172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201583 : Forces 13 101 12 [1,3,0,0,0,10,5,8,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step127416 : Forces 13 101 11 [1,3,0,0,0,10,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step201579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201580⟩, step201581⟩, step201582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127417 : Forces 13 101 11 [1,3,0,0,0,0,5,8,6,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step70073 : Forces 13 101 10 [1,3,0,0,0,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step127412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127413⟩, step127414⟩, step127415⟩, step127416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32719 : Forces 13 101 9 [1,3,0,0,0,0,5,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70073
  decide +kernel

theorem step127418 : Forces 13 101 11 [1,3,0,0,0,0,5,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step127419 : Forces 13 101 11 [1,3,10,0,0,0,5,0,6,8,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201584 : Forces 13 101 12 [1,3,0,10,0,0,5,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201585 : Forces 13 101 12 [1,3,11,10,0,0,5,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201586 : Forces 13 101 12 [1,3,0,10,11,0,5,0,6,8,7,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step292174 : Forces 13 101 13 [1,3,0,10,0,11,5,0,6,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292175 : Forces 13 101 13 [1,3,12,10,0,11,5,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292176 : Forces 13 101 13 [1,3,0,10,12,11,5,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step292177 : Forces 13 101 13 [1,3,0,10,0,11,5,12,6,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201587 : Forces 13 101 12 [1,3,0,10,0,11,5,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step292174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292175⟩, True.intro⟩, step292176⟩, True.intro⟩, True.intro⟩, step292177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201588 : Forces 13 101 12 [1,3,0,10,0,0,5,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step127420 : Forces 13 101 11 [1,3,0,10,0,0,5,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step201584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201585⟩, True.intro⟩, step201586⟩, step201587⟩, True.intro⟩, step201588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201589 : Forces 13 101 12 [1,3,0,0,10,0,5,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201590 : Forces 13 101 12 [1,3,11,0,10,0,5,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201591 : Forces 13 101 12 [1,3,0,11,10,0,5,0,6,8,7,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step201592 : Forces 13 101 12 [1,3,0,0,10,11,5,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step201593 : Forces 13 101 12 [1,3,0,0,10,0,5,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step127421 : Forces 13 101 11 [1,3,0,0,10,0,5,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step201589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201590⟩, step201591⟩, True.intro⟩, step201592⟩, True.intro⟩, step201593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127422 : Forces 13 101 11 [1,3,0,0,0,10,5,0,6,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127423 : Forces 13 101 11 [1,3,0,0,0,0,5,10,6,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step70074 : Forces 13 101 10 [1,3,0,0,0,0,5,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step127418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127419⟩, step127420⟩, step127421⟩, step127422⟩, True.intro⟩, step127423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32720 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step70074
  decide +kernel

theorem step14555 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
