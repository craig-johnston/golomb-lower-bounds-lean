import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23817 : Forces 13 101 9 [1,2,0,0,0,0,5,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23818 : Forces 13 101 9 [1,2,8,0,0,0,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53208 : Forces 13 101 10 [1,2,0,8,0,0,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53209 : Forces 13 101 10 [1,2,9,8,0,0,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104206 : Forces 13 101 11 [1,2,0,8,9,0,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104207 : Forces 13 101 11 [1,2,10,8,9,0,5,0,6,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step257410 : Forces 13 101 13 [1,2,0,8,9,10,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257411 : Forces 13 101 13 [1,2,12,8,9,10,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step257412 : Forces 13 101 13 [1,2,0,8,9,10,5,12,6,0,7,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step257413 : Forces 13 101 13 [1,2,0,8,9,10,5,0,6,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step169722 : Forces 13 101 12 [1,2,0,8,9,10,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257412⟩, True.intro⟩, step257413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104208 : Forces 13 101 11 [1,2,0,8,9,10,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169722
  decide +kernel

theorem step104209 : Forces 13 101 11 [1,2,0,8,9,0,5,10,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104210 : Forces 13 101 11 [1,2,0,8,9,0,5,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step53210 : Forces 13 101 10 [1,2,0,8,9,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104207⟩, True.intro⟩, True.intro⟩, step104208⟩, True.intro⟩, step104209⟩, True.intro⟩, step104210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104211 : Forces 13 101 11 [1,2,0,8,0,9,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step104212 : Forces 13 101 11 [1,2,10,8,0,9,5,0,6,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step257414 : Forces 13 101 13 [1,2,0,8,10,9,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257415 : Forces 13 101 13 [1,2,12,8,10,9,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257416 : Forces 13 101 13 [1,2,0,8,10,9,5,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step257417 : Forces 13 101 13 [1,2,0,8,10,9,5,0,6,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step169723 : Forces 13 101 12 [1,2,0,8,10,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257416⟩, True.intro⟩, step257417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104213 : Forces 13 101 11 [1,2,0,8,10,9,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169723
  decide +kernel

theorem step257418 : Forces 13 101 13 [1,2,0,8,0,9,5,10,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257419 : Forces 13 101 13 [1,2,12,8,0,9,5,10,6,0,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step257420 : Forces 13 101 13 [1,2,0,8,12,9,5,10,6,0,7,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step257421 : Forces 13 101 13 [1,2,0,8,0,9,5,10,6,12,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169724 : Forces 13 101 12 [1,2,0,8,0,9,5,10,6,0,7,4] [] Required := by
  refine splitGap ?_ step257418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257419⟩, True.intro⟩, step257420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104214 : Forces 13 101 11 [1,2,0,8,0,9,5,10,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169724
  decide +kernel

theorem step104215 : Forces 13 101 11 [1,2,0,8,0,9,5,0,6,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53211 : Forces 13 101 10 [1,2,0,8,0,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104212⟩, True.intro⟩, step104213⟩, True.intro⟩, True.intro⟩, step104214⟩, True.intro⟩, step104215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104216 : Forces 13 101 11 [1,2,0,8,0,0,5,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step104217 : Forces 13 101 11 [1,2,10,8,0,0,5,9,6,0,7,4] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step104218 : Forces 13 101 11 [1,2,0,8,10,0,5,9,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104219 : Forces 13 101 11 [1,2,0,8,0,10,5,9,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step104220 : Forces 13 101 11 [1,2,0,8,0,0,5,9,6,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53212 : Forces 13 101 10 [1,2,0,8,0,0,5,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step104216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104217⟩, True.intro⟩, step104218⟩, step104219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104221 : Forces 13 101 11 [1,2,0,8,0,0,5,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step104222 : Forces 13 101 11 [1,2,10,8,0,0,5,0,6,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257422 : Forces 13 101 13 [1,2,0,8,10,0,5,0,6,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257423 : Forces 13 101 13 [1,2,12,8,10,0,5,0,6,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step257424 : Forces 13 101 13 [1,2,0,8,10,12,5,0,6,9,7,4] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step257425 : Forces 13 101 13 [1,2,0,8,10,0,5,12,6,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169725 : Forces 13 101 12 [1,2,0,8,10,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step257422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257423⟩, True.intro⟩, True.intro⟩, step257424⟩, True.intro⟩, step257425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104223 : Forces 13 101 11 [1,2,0,8,10,0,5,0,6,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169725
  decide +kernel

theorem step104224 : Forces 13 101 11 [1,2,0,8,0,10,5,0,6,9,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step104225 : Forces 13 101 11 [1,2,0,8,0,0,5,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step53213 : Forces 13 101 10 [1,2,0,8,0,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step104221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104222⟩, True.intro⟩, step104223⟩, step104224⟩, True.intro⟩, step104225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23819 : Forces 13 101 9 [1,2,0,8,0,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step53208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53209⟩, True.intro⟩, step53210⟩, step53211⟩, True.intro⟩, step53212⟩, True.intro⟩, step53213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53214 : Forces 13 101 10 [1,2,0,0,8,0,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53215 : Forces 13 101 10 [1,2,9,0,8,0,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104226 : Forces 13 101 11 [1,2,0,9,8,0,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104227 : Forces 13 101 11 [1,2,10,9,8,0,5,0,6,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step257426 : Forces 13 101 13 [1,2,0,9,8,10,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257427 : Forces 13 101 13 [1,2,12,9,8,10,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step257428 : Forces 13 101 13 [1,2,0,9,8,10,5,12,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step257429 : Forces 13 101 13 [1,2,0,9,8,10,5,0,6,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step169726 : Forces 13 101 12 [1,2,0,9,8,10,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257428⟩, True.intro⟩, step257429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104228 : Forces 13 101 11 [1,2,0,9,8,10,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169726
  decide +kernel

theorem step104229 : Forces 13 101 11 [1,2,0,9,8,0,5,10,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104230 : Forces 13 101 11 [1,2,0,9,8,0,5,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step53216 : Forces 13 101 10 [1,2,0,9,8,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104227⟩, True.intro⟩, True.intro⟩, step104228⟩, True.intro⟩, step104229⟩, True.intro⟩, step104230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104231 : Forces 13 101 11 [1,2,0,0,8,9,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104232 : Forces 13 101 11 [1,2,10,0,8,9,5,0,6,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step257430 : Forces 13 101 13 [1,2,0,10,8,9,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257431 : Forces 13 101 13 [1,2,12,10,8,9,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257432 : Forces 13 101 13 [1,2,0,10,8,9,5,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step257433 : Forces 13 101 13 [1,2,0,10,8,9,5,0,6,12,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step169727 : Forces 13 101 12 [1,2,0,10,8,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257432⟩, True.intro⟩, step257433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104233 : Forces 13 101 11 [1,2,0,10,8,9,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169727
  decide +kernel

theorem step104234 : Forces 13 101 11 [1,2,0,0,8,9,5,10,6,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104235 : Forces 13 101 11 [1,2,0,0,8,9,5,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step53217 : Forces 13 101 10 [1,2,0,0,8,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104232⟩, step104233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104234⟩, True.intro⟩, step104235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53218 : Forces 13 101 10 [1,2,0,0,8,0,5,9,6,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step104236 : Forces 13 101 11 [1,2,0,0,8,0,5,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104237 : Forces 13 101 11 [1,2,10,0,8,0,5,0,6,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step257434 : Forces 13 101 13 [1,2,0,10,8,0,5,0,6,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257435 : Forces 13 101 13 [1,2,12,10,8,0,5,0,6,9,7,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step257436 : Forces 13 101 13 [1,2,0,10,8,12,5,0,6,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257437 : Forces 13 101 13 [1,2,0,10,8,0,5,12,6,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169728 : Forces 13 101 12 [1,2,0,10,8,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step257434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257435⟩, True.intro⟩, True.intro⟩, step257436⟩, True.intro⟩, step257437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104238 : Forces 13 101 11 [1,2,0,10,8,0,5,0,6,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169728
  decide +kernel

theorem step104239 : Forces 13 101 11 [1,2,0,0,8,10,5,0,6,9,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step104240 : Forces 13 101 11 [1,2,0,0,8,0,5,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step53219 : Forces 13 101 10 [1,2,0,0,8,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step104236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104237⟩, step104238⟩, True.intro⟩, step104239⟩, True.intro⟩, step104240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23820 : Forces 13 101 9 [1,2,0,0,8,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step53214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53215⟩, step53216⟩, True.intro⟩, step53217⟩, True.intro⟩, step53218⟩, True.intro⟩, step53219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53220 : Forces 13 101 10 [1,2,0,0,0,8,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53221 : Forces 13 101 10 [1,2,9,0,0,8,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104241 : Forces 13 101 11 [1,2,0,9,0,8,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step104242 : Forces 13 101 11 [1,2,10,9,0,8,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step257438 : Forces 13 101 13 [1,2,0,9,10,8,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257439 : Forces 13 101 13 [1,2,12,9,10,8,5,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step257440 : Forces 13 101 13 [1,2,0,9,10,8,5,12,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step257441 : Forces 13 101 13 [1,2,0,9,10,8,5,0,6,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step169729 : Forces 13 101 12 [1,2,0,9,10,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257440⟩, True.intro⟩, step257441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104243 : Forces 13 101 11 [1,2,0,9,10,8,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169729
  decide +kernel

theorem step104244 : Forces 13 101 11 [1,2,0,9,0,8,5,10,6,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104245 : Forces 13 101 11 [1,2,0,9,0,8,5,0,6,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53222 : Forces 13 101 10 [1,2,0,9,0,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104242⟩, True.intro⟩, step104243⟩, True.intro⟩, True.intro⟩, step104244⟩, True.intro⟩, step104245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104246 : Forces 13 101 11 [1,2,0,0,9,8,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104247 : Forces 13 101 11 [1,2,10,0,9,8,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step257442 : Forces 13 101 13 [1,2,0,10,9,8,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257443 : Forces 13 101 13 [1,2,12,10,9,8,5,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step257444 : Forces 13 101 13 [1,2,0,10,9,8,5,12,6,0,7,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257445 : Forces 13 101 13 [1,2,0,10,9,8,5,0,6,12,7,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step169730 : Forces 13 101 12 [1,2,0,10,9,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step257442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257444⟩, True.intro⟩, step257445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104248 : Forces 13 101 11 [1,2,0,10,9,8,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169730
  decide +kernel

theorem step104249 : Forces 13 101 11 [1,2,0,0,9,8,5,10,6,0,7,4] [] Required := by
  refine priced 9999 [(230,p 0x64c5246290314716a3133c718838c2),(919,p 0x19314914a40d24418820c2),(345,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104250 : Forces 13 101 11 [1,2,0,0,9,8,5,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step53223 : Forces 13 101 10 [1,2,0,0,9,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step104246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104247⟩, step104248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104249⟩, True.intro⟩, step104250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53224 : Forces 13 101 10 [1,2,0,0,0,8,5,9,6,0,7,4] [] Required := by
  refine priced 9998 [(80,p 0x19314918a40b51c528c4d33c718838c2),(1205,p 0x64c524529044d24418820c2),(201,p 0x2e52923cd24418820c2),(120,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step53225 : Forces 13 101 10 [1,2,0,0,0,8,5,0,6,9,7,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23821 : Forces 13 101 9 [1,2,0,0,0,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step53220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53221⟩, step53222⟩, step53223⟩, True.intro⟩, True.intro⟩, step53224⟩, True.intro⟩, step53225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23822 : Forces 13 101 9 [1,2,0,0,0,0,5,8,6,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x326292314816a3934cf2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step53226 : Forces 13 101 10 [1,2,0,0,0,0,5,0,6,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step53227 : Forces 13 101 10 [1,2,9,0,0,0,5,0,6,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53228 : Forces 13 101 10 [1,2,0,9,0,0,5,0,6,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step104251 : Forces 13 101 11 [1,2,0,0,9,0,5,0,6,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104252 : Forces 13 101 11 [1,2,10,0,9,0,5,0,6,8,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step104253 : Forces 13 101 11 [1,2,0,10,9,0,5,0,6,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104254 : Forces 13 101 11 [1,2,0,0,9,10,5,0,6,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104255 : Forces 13 101 11 [1,2,0,0,9,0,5,10,6,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step53229 : Forces 13 101 10 [1,2,0,0,9,0,5,0,6,8,7,4] [] Required := by
  refine splitGap ?_ step104251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104252⟩, step104253⟩, True.intro⟩, step104254⟩, True.intro⟩, step104255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53230 : Forces 13 101 10 [1,2,0,0,0,9,5,0,6,8,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step53231 : Forces 13 101 10 [1,2,0,0,0,0,5,9,6,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23823 : Forces 13 101 9 [1,2,0,0,0,0,5,0,6,8,7,4] [] Required := by
  refine splitGap ?_ step53226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53227⟩, step53228⟩, step53229⟩, step53230⟩, True.intro⟩, step53231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10868 : Forces 13 101 8 [1,2,0,0,0,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step23817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23818⟩, step23819⟩, step23820⟩, step23821⟩, True.intro⟩, step23822⟩, True.intro⟩, step23823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10869 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10870 : Forces 13 101 8 [1,2,7,0,0,0,5,0,0,6,0,4] [] Required := by
  refine priced 10001 [(625,p 0xc98b51954a41c8a258a41852082902),(208,p 0xc98b51954941c89e58841842082102),(209,p 0xc98b5154c841c89e58841842082102),(416,p 0xc98b5154c841c79e58841842082102),(834,p 0xc96b51544841c79a2108)] ?_
  decide +kernel

theorem step23824 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23825 : Forces 13 101 9 [1,2,8,7,0,0,5,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step23826 : Forces 13 101 9 [1,2,0,7,8,0,5,0,0,6,0,4] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53232 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53233 : Forces 13 101 10 [1,2,9,7,0,8,5,0,0,6,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step53234 : Forces 13 101 10 [1,2,0,7,9,8,5,0,0,6,0,4] [] Required := by
  refine priced 9996 [(95,p 0x3262d4659310718830a4144a083c718838c2),(381,p 0x3262d46592d0714830941442083c718838c2),(476,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step104256 : Forces 13 101 11 [1,2,0,7,0,8,5,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104257 : Forces 13 101 11 [1,2,10,7,0,8,5,9,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step104258 : Forces 13 101 11 [1,2,0,7,10,8,5,9,0,6,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step104259 : Forces 13 101 11 [1,2,0,7,0,8,5,9,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104260 : Forces 13 101 11 [1,2,0,7,0,8,5,9,0,6,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53235 : Forces 13 101 10 [1,2,0,7,0,8,5,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step104256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104257⟩, True.intro⟩, step104258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104259⟩, True.intro⟩, step104260⟩, True.intro⟩
  decide +kernel

theorem step53236 : Forces 13 101 10 [1,2,0,7,0,8,5,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53237 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23827 : Forces 13 101 9 [1,2,0,7,0,8,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step53232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53233⟩, True.intro⟩, step53234⟩, True.intro⟩, True.intro⟩, step53235⟩, step53236⟩, True.intro⟩, step53237⟩, True.intro⟩
  decide +kernel

theorem step53238 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53239 : Forces 13 101 10 [1,2,9,7,0,0,5,8,0,6,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step53240 : Forces 13 101 10 [1,2,0,7,9,0,5,8,0,6,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104261 : Forces 13 101 11 [1,2,0,7,0,9,5,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104262 : Forces 13 101 11 [1,2,10,7,0,9,5,8,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104263 : Forces 13 101 11 [1,2,0,7,10,9,5,8,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104264 : Forces 13 101 11 [1,2,0,7,0,9,5,8,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step104265 : Forces 13 101 11 [1,2,0,7,0,9,5,8,0,6,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step53241 : Forces 13 101 10 [1,2,0,7,0,9,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step104261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104262⟩, True.intro⟩, step104263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104264⟩, True.intro⟩, step104265⟩, True.intro⟩
  decide +kernel

theorem step53242 : Forces 13 101 10 [1,2,0,7,0,0,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step53243 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23828 : Forces 13 101 9 [1,2,0,7,0,0,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step53238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53239⟩, True.intro⟩, step53240⟩, step53241⟩, True.intro⟩, True.intro⟩, step53242⟩, True.intro⟩, step53243⟩, True.intro⟩
  decide +kernel

theorem step23829 : Forces 13 101 9 [1,2,0,7,0,0,5,0,8,6,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step53244 : Forces 13 101 10 [1,2,0,7,0,0,5,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53245 : Forces 13 101 10 [1,2,9,7,0,0,5,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104266 : Forces 13 101 11 [1,2,0,7,9,0,5,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104267 : Forces 13 101 11 [1,2,10,7,9,0,5,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169731 : Forces 13 101 12 [1,2,0,7,9,10,5,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step169732 : Forces 13 101 12 [1,2,11,7,9,10,5,0,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169733 : Forces 13 101 12 [1,2,0,7,9,10,5,11,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169734 : Forces 13 101 12 [1,2,0,7,9,10,5,0,11,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step104268 : Forces 13 101 11 [1,2,0,7,9,10,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step169731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169733⟩, step169734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169735 : Forces 13 101 12 [1,2,0,7,9,0,5,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169736 : Forces 13 101 12 [1,2,11,7,9,0,5,10,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169737 : Forces 13 101 12 [1,2,0,7,9,11,5,10,0,6,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169738 : Forces 13 101 12 [1,2,0,7,9,0,5,10,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step104269 : Forces 13 101 11 [1,2,0,7,9,0,5,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step169735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169736⟩, True.intro⟩, True.intro⟩, step169737⟩, True.intro⟩, True.intro⟩, step169738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104270 : Forces 13 101 11 [1,2,0,7,9,0,5,0,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step53246 : Forces 13 101 10 [1,2,0,7,9,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step104266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104267⟩, True.intro⟩, True.intro⟩, step104268⟩, True.intro⟩, step104269⟩, step104270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53247 : Forces 13 101 10 [1,2,0,7,0,9,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53248 : Forces 13 101 10 [1,2,0,7,0,0,5,9,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53249 : Forces 13 101 10 [1,2,0,7,0,0,5,0,9,6,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23830 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step53244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53245⟩, True.intro⟩, step53246⟩, step53247⟩, True.intro⟩, step53248⟩, step53249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10871 : Forces 13 101 8 [1,2,0,7,0,0,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23825⟩, True.intro⟩, step23826⟩, step23827⟩, True.intro⟩, step23828⟩, step23829⟩, True.intro⟩, step23830⟩, True.intro⟩
  decide +kernel

end Pure13L101
