import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45571 : Forces 13 101 9 [2,1,0,0,7,0,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45572 : Forces 13 101 9 [2,1,8,0,7,0,0,0,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157321 : Forces 13 101 11 [2,1,0,8,7,0,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step157322 : Forces 13 101 11 [2,1,10,8,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step239961 : Forces 13 101 12 [2,1,0,8,7,10,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239962 : Forces 13 101 12 [2,1,11,8,7,10,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step335401 : Forces 13 101 13 [2,1,0,8,7,10,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335402 : Forces 13 101 13 [2,1,12,8,7,10,11,0,6,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step396961 : Forces 13 101 14 [2,1,0,8,7,10,11,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396962 : Forces 13 101 14 [2,1,13,8,7,10,11,12,6,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step396963 : Forces 13 101 14 [2,1,0,8,7,10,11,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step335403 : Forces 13 101 13 [2,1,0,8,7,10,11,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335404 : Forces 13 101 13 [2,1,0,8,7,10,11,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239963 : Forces 13 101 12 [2,1,0,8,7,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335403⟩, True.intro⟩, step335404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239964 : Forces 13 101 12 [2,1,0,8,7,10,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step239965 : Forces 13 101 12 [2,1,0,8,7,10,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157323 : Forces 13 101 11 [2,1,0,8,7,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239963⟩, step239964⟩, True.intro⟩, step239965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239966 : Forces 13 101 12 [2,1,0,8,7,0,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239967 : Forces 13 101 12 [2,1,11,8,7,0,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335405 : Forces 13 101 13 [2,1,0,8,7,11,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335406 : Forces 13 101 13 [2,1,12,8,7,11,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step335407 : Forces 13 101 13 [2,1,0,8,7,11,10,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335408 : Forces 13 101 13 [2,1,0,8,7,11,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239968 : Forces 13 101 12 [2,1,0,8,7,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335407⟩, True.intro⟩, step335408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239969 : Forces 13 101 12 [2,1,0,8,7,0,10,11,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step335409 : Forces 13 101 13 [2,1,0,8,7,0,10,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335410 : Forces 13 101 13 [2,1,12,8,7,0,10,0,6,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step335411 : Forces 13 101 13 [2,1,0,8,7,12,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step335412 : Forces 13 101 13 [2,1,0,8,7,0,10,12,6,11,5,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step239970 : Forces 13 101 12 [2,1,0,8,7,0,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335410⟩, True.intro⟩, True.intro⟩, step335411⟩, True.intro⟩, step335412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157324 : Forces 13 101 11 [2,1,0,8,7,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239967⟩, True.intro⟩, True.intro⟩, step239968⟩, True.intro⟩, step239969⟩, True.intro⟩, step239970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157325 : Forces 13 101 11 [2,1,0,8,7,0,0,10,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step157326 : Forces 13 101 11 [2,1,0,8,7,0,0,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93736 : Forces 13 101 10 [2,1,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157322⟩, True.intro⟩, True.intro⟩, step157323⟩, step157324⟩, step157325⟩, True.intro⟩, step157326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45573 : Forces 13 101 9 [2,1,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93736
  decide +kernel

theorem step157327 : Forces 13 101 11 [2,1,0,0,7,8,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157328 : Forces 13 101 11 [2,1,10,0,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step239971 : Forces 13 101 12 [2,1,0,10,7,8,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239972 : Forces 13 101 12 [2,1,11,10,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step335413 : Forces 13 101 13 [2,1,0,10,7,8,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335414 : Forces 13 101 13 [2,1,12,10,7,8,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396964 : Forces 13 101 14 [2,1,0,10,7,8,11,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396965 : Forces 13 101 14 [2,1,13,10,7,8,11,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step396966 : Forces 13 101 14 [2,1,0,10,7,8,11,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step335415 : Forces 13 101 13 [2,1,0,10,7,8,11,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335416 : Forces 13 101 13 [2,1,0,10,7,8,11,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239973 : Forces 13 101 12 [2,1,0,10,7,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335415⟩, True.intro⟩, step335416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239974 : Forces 13 101 12 [2,1,0,10,7,8,0,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step239975 : Forces 13 101 12 [2,1,0,10,7,8,0,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step157329 : Forces 13 101 11 [2,1,0,10,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239973⟩, step239974⟩, True.intro⟩, step239975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239976 : Forces 13 101 12 [2,1,0,0,7,8,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396967 : Forces 13 101 14 [2,1,11,0,7,8,10,0,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396968 : Forces 13 101 14 [2,1,11,13,7,8,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step448937 : Forces 13 101 17 [2,1,11,0,7,8,10,13,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448938 : Forces 13 101 17 [2,1,11,16,7,8,10,13,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step448939 : Forces 13 101 17 [2,1,11,0,7,8,10,13,6,16,5,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443389 : Forces 13 101 16 [2,1,11,0,7,8,10,13,6,0,5,4] [] Required := by
  refine splitGap ?_ step448937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429482 : Forces 13 101 15 [2,1,11,0,7,8,10,13,6,0,5,4] [] Required := by
  refine advance 4 6 ?_ step443389
  decide +kernel

theorem step396969 : Forces 13 101 14 [2,1,11,0,7,8,10,13,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429482
  decide +kernel

theorem step396970 : Forces 13 101 14 [2,1,11,0,7,8,10,0,6,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step335417 : Forces 13 101 13 [2,1,11,0,7,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step396967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396969⟩, True.intro⟩, step396970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239977 : Forces 13 101 12 [2,1,11,0,7,8,10,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335417
  decide +kernel

theorem step239978 : Forces 13 101 12 [2,1,0,11,7,8,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335418 : Forces 13 101 13 [2,1,0,0,7,8,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335419 : Forces 13 101 13 [2,1,12,0,7,8,10,11,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335420 : Forces 13 101 13 [2,1,0,12,7,8,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335421 : Forces 13 101 13 [2,1,0,0,7,8,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239979 : Forces 13 101 12 [2,1,0,0,7,8,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335419⟩, step335420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239980 : Forces 13 101 12 [2,1,0,0,7,8,10,0,6,11,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step157330 : Forces 13 101 11 [2,1,0,0,7,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239977⟩, step239978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239979⟩, True.intro⟩, step239980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239981 : Forces 13 101 12 [2,1,0,0,7,8,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239982 : Forces 13 101 12 [2,1,11,0,7,8,0,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step335422 : Forces 13 101 13 [2,1,0,11,7,8,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335423 : Forces 13 101 13 [2,1,12,11,7,8,0,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396971 : Forces 13 101 14 [2,1,0,11,7,8,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396972 : Forces 13 101 14 [2,1,13,11,7,8,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step396973 : Forces 13 101 14 [2,1,0,11,7,8,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step335424 : Forces 13 101 13 [2,1,0,11,7,8,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step396971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335425 : Forces 13 101 13 [2,1,0,11,7,8,0,10,6,12,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239983 : Forces 13 101 12 [2,1,0,11,7,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335424⟩, True.intro⟩, True.intro⟩, step335425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335426 : Forces 13 101 13 [2,1,0,0,7,8,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335427 : Forces 13 101 13 [2,1,12,0,7,8,11,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335428 : Forces 13 101 13 [2,1,0,12,7,8,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335429 : Forces 13 101 13 [2,1,0,0,7,8,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239984 : Forces 13 101 12 [2,1,0,0,7,8,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335427⟩, step335428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239985 : Forces 13 101 12 [2,1,0,0,7,8,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157331 : Forces 13 101 11 [2,1,0,0,7,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step239981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239982⟩, step239983⟩, True.intro⟩, True.intro⟩, step239984⟩, True.intro⟩, True.intro⟩, step239985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157332 : Forces 13 101 11 [2,1,0,0,7,8,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93737 : Forces 13 101 10 [2,1,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157328⟩, step157329⟩, True.intro⟩, True.intro⟩, step157330⟩, step157331⟩, True.intro⟩, step157332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45574 : Forces 13 101 9 [2,1,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93737
  decide +kernel

theorem step157333 : Forces 13 101 11 [2,1,0,0,7,0,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step335430 : Forces 13 101 13 [2,1,10,0,7,0,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step335431 : Forces 13 101 13 [2,1,10,12,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429483 : Forces 13 101 15 [2,1,10,0,7,12,8,0,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429484 : Forces 13 101 15 [2,1,10,14,7,12,8,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step429485 : Forces 13 101 15 [2,1,10,0,7,12,8,14,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step429486 : Forces 13 101 15 [2,1,10,0,7,12,8,0,6,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step396974 : Forces 13 101 14 [2,1,10,0,7,12,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step429483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429485⟩, True.intro⟩, step429486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335432 : Forces 13 101 13 [2,1,10,0,7,12,8,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396974
  decide +kernel

theorem step429487 : Forces 13 101 15 [2,1,10,0,7,0,8,12,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429488 : Forces 13 101 15 [2,1,10,14,7,0,8,12,6,0,5,4] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143188)] ?_
  decide +kernel

theorem step443390 : Forces 13 101 16 [2,1,10,0,7,14,8,12,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443391 : Forces 13 101 16 [2,1,10,15,7,14,8,12,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step443392 : Forces 13 101 16 [2,1,10,0,7,14,8,12,6,15,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step429489 : Forces 13 101 15 [2,1,10,0,7,14,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step443390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429490 : Forces 13 101 15 [2,1,10,0,7,0,8,12,6,14,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step396975 : Forces 13 101 14 [2,1,10,0,7,0,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step429487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429488⟩, True.intro⟩, step429489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335433 : Forces 13 101 13 [2,1,10,0,7,0,8,12,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396975
  decide +kernel

theorem step335434 : Forces 13 101 13 [2,1,10,0,7,0,8,0,6,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step239986 : Forces 13 101 12 [2,1,10,0,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step335431⟩, True.intro⟩, step335432⟩, True.intro⟩, step335433⟩, True.intro⟩, step335434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157334 : Forces 13 101 11 [2,1,10,0,7,0,8,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step239986
  decide +kernel

theorem step239987 : Forces 13 101 12 [2,1,0,10,7,0,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239988 : Forces 13 101 12 [2,1,11,10,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335435 : Forces 13 101 13 [2,1,0,10,7,11,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335436 : Forces 13 101 13 [2,1,12,10,7,11,8,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step335437 : Forces 13 101 13 [2,1,0,10,7,11,8,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335438 : Forces 13 101 13 [2,1,0,10,7,11,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239989 : Forces 13 101 12 [2,1,0,10,7,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335437⟩, True.intro⟩, step335438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239990 : Forces 13 101 12 [2,1,0,10,7,0,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step239991 : Forces 13 101 12 [2,1,0,10,7,0,8,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step157335 : Forces 13 101 11 [2,1,0,10,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239988⟩, True.intro⟩, True.intro⟩, step239989⟩, True.intro⟩, step239990⟩, True.intro⟩, step239991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239992 : Forces 13 101 12 [2,1,0,0,7,10,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396976 : Forces 13 101 14 [2,1,11,0,7,10,8,0,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396977 : Forces 13 101 14 [2,1,11,13,7,10,8,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443393 : Forces 13 101 16 [2,1,11,0,7,10,8,13,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443394 : Forces 13 101 16 [2,1,11,15,7,10,8,13,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step443395 : Forces 13 101 16 [2,1,11,0,7,10,8,13,6,15,5,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step429491 : Forces 13 101 15 [2,1,11,0,7,10,8,13,6,0,5,4] [] Required := by
  refine splitGap ?_ step443393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396978 : Forces 13 101 14 [2,1,11,0,7,10,8,13,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429491
  decide +kernel

theorem step396979 : Forces 13 101 14 [2,1,11,0,7,10,8,0,6,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step335439 : Forces 13 101 13 [2,1,11,0,7,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step396976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396978⟩, True.intro⟩, step396979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239993 : Forces 13 101 12 [2,1,11,0,7,10,8,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335439
  decide +kernel

theorem step239994 : Forces 13 101 12 [2,1,0,11,7,10,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step239995 : Forces 13 101 12 [2,1,0,0,7,10,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step239996 : Forces 13 101 12 [2,1,0,0,7,10,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157336 : Forces 13 101 11 [2,1,0,0,7,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239993⟩, step239994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239995⟩, True.intro⟩, step239996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239997 : Forces 13 101 12 [2,1,0,0,7,0,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396980 : Forces 13 101 14 [2,1,11,0,7,0,8,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396981 : Forces 13 101 14 [2,1,11,13,7,0,8,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443396 : Forces 13 101 16 [2,1,11,0,7,13,8,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450448 : Forces 13 101 18 [2,1,11,15,7,13,8,10,6,0,5,4] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450449 : Forces 13 101 18 [2,1,11,15,7,13,8,10,6,17,5,4] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step448940 : Forces 13 101 17 [2,1,11,15,7,13,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step450448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443397 : Forces 13 101 16 [2,1,11,15,7,13,8,10,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step448940
  decide +kernel

theorem step443398 : Forces 13 101 16 [2,1,11,0,7,13,8,10,6,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step429492 : Forces 13 101 15 [2,1,11,0,7,13,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step443396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396982 : Forces 13 101 14 [2,1,11,0,7,13,8,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429492
  decide +kernel

theorem step396983 : Forces 13 101 14 [2,1,11,0,7,0,8,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step335440 : Forces 13 101 13 [2,1,11,0,7,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step396980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396981⟩, True.intro⟩, step396982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239998 : Forces 13 101 12 [2,1,11,0,7,0,8,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335440
  decide +kernel

theorem step239999 : Forces 13 101 12 [2,1,0,11,7,0,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step240000 : Forces 13 101 12 [2,1,0,0,7,11,8,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240001 : Forces 13 101 12 [2,1,0,0,7,0,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157337 : Forces 13 101 11 [2,1,0,0,7,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step239997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239998⟩, step239999⟩, True.intro⟩, step240000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240002 : Forces 13 101 12 [2,1,0,0,7,0,8,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step240003 : Forces 13 101 12 [2,1,11,0,7,0,8,0,6,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step335441 : Forces 13 101 13 [2,1,0,11,7,0,8,0,6,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335442 : Forces 13 101 13 [2,1,12,11,7,0,8,0,6,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335443 : Forces 13 101 13 [2,1,0,11,7,12,8,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step335444 : Forces 13 101 13 [2,1,0,11,7,0,8,12,6,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step240004 : Forces 13 101 12 [2,1,0,11,7,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step335441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335442⟩, True.intro⟩, True.intro⟩, step335443⟩, True.intro⟩, step335444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240005 : Forces 13 101 12 [2,1,0,0,7,11,8,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240006 : Forces 13 101 12 [2,1,0,0,7,0,8,11,6,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step157338 : Forces 13 101 11 [2,1,0,0,7,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step240002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240003⟩, step240004⟩, True.intro⟩, step240005⟩, True.intro⟩, step240006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93738 : Forces 13 101 10 [2,1,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157334⟩, step157335⟩, True.intro⟩, step157336⟩, True.intro⟩, step157337⟩, True.intro⟩, step157338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45575 : Forces 13 101 9 [2,1,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93738
  decide +kernel

theorem step157339 : Forces 13 101 11 [2,1,0,0,7,0,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157340 : Forces 13 101 11 [2,1,10,0,7,0,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step157341 : Forces 13 101 11 [2,1,0,10,7,0,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step240007 : Forces 13 101 12 [2,1,0,0,7,10,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240008 : Forces 13 101 12 [2,1,11,0,7,10,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step240009 : Forces 13 101 12 [2,1,0,11,7,10,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335445 : Forces 13 101 13 [2,1,0,0,7,10,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step448941 : Forces 13 101 17 [2,1,12,0,7,10,11,8,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448942 : Forces 13 101 17 [2,1,12,16,7,10,11,8,6,0,5,4] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step448943 : Forces 13 101 17 [2,1,12,0,7,10,11,8,6,16,5,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step443399 : Forces 13 101 16 [2,1,12,0,7,10,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step448941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429493 : Forces 13 101 15 [2,1,12,0,7,10,11,8,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step443399
  decide +kernel

theorem step396984 : Forces 13 101 14 [2,1,12,0,7,10,11,8,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step429493
  decide +kernel

theorem step335446 : Forces 13 101 13 [2,1,12,0,7,10,11,8,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step396984
  decide +kernel

theorem step335447 : Forces 13 101 13 [2,1,0,12,7,10,11,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step335448 : Forces 13 101 13 [2,1,0,0,7,10,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step240010 : Forces 13 101 12 [2,1,0,0,7,10,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335446⟩, step335447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240011 : Forces 13 101 12 [2,1,0,0,7,10,0,8,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157342 : Forces 13 101 11 [2,1,0,0,7,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240008⟩, step240009⟩, True.intro⟩, True.intro⟩, step240010⟩, True.intro⟩, True.intro⟩, step240011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240012 : Forces 13 101 12 [2,1,0,0,7,0,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step240013 : Forces 13 101 12 [2,1,11,0,7,0,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step240014 : Forces 13 101 12 [2,1,0,11,7,0,10,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step240015 : Forces 13 101 12 [2,1,0,0,7,11,10,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240016 : Forces 13 101 12 [2,1,0,0,7,0,10,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157343 : Forces 13 101 11 [2,1,0,0,7,0,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240013⟩, step240014⟩, True.intro⟩, step240015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157344 : Forces 13 101 11 [2,1,0,0,7,0,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93739 : Forces 13 101 10 [2,1,0,0,7,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step157339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157340⟩, step157341⟩, True.intro⟩, step157342⟩, step157343⟩, True.intro⟩, True.intro⟩, step157344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45576 : Forces 13 101 9 [2,1,0,0,7,0,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93739
  decide +kernel

theorem step45577 : Forces 13 101 9 [2,1,0,0,7,0,0,0,6,8,5,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20075 : Forces 13 101 8 [2,1,0,0,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step45571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45572⟩, step45573⟩, True.intro⟩, step45574⟩, step45575⟩, step45576⟩, True.intro⟩, step45577⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
