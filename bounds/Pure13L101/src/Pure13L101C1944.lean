import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46612 : Forces 13 101 9 [3,1,0,0,0,0,5,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46613 : Forces 13 101 9 [3,1,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160083 : Forces 13 101 11 [3,1,0,8,0,0,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160084 : Forces 13 101 11 [3,1,10,8,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step244392 : Forces 13 101 12 [3,1,0,8,10,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244393 : Forces 13 101 12 [3,1,11,8,10,0,5,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step340435 : Forces 13 101 13 [3,1,0,8,10,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340436 : Forces 13 101 13 [3,1,12,8,10,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340437 : Forces 13 101 13 [3,1,0,8,10,11,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340438 : Forces 13 101 13 [3,1,0,8,10,11,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step244394 : Forces 13 101 12 [3,1,0,8,10,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340437⟩, True.intro⟩, step340438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340439 : Forces 13 101 13 [3,1,0,8,10,0,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340440 : Forces 13 101 13 [3,1,12,8,10,0,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340441 : Forces 13 101 13 [3,1,0,8,10,12,5,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step340442 : Forces 13 101 13 [3,1,0,8,10,0,5,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244395 : Forces 13 101 12 [3,1,0,8,10,0,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340440⟩, True.intro⟩, True.intro⟩, step340441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244396 : Forces 13 101 12 [3,1,0,8,10,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step160085 : Forces 13 101 11 [3,1,0,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244393⟩, True.intro⟩, True.intro⟩, step244394⟩, True.intro⟩, step244395⟩, True.intro⟩, step244396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244397 : Forces 13 101 12 [3,1,0,8,0,10,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244398 : Forces 13 101 12 [3,1,11,8,0,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340443 : Forces 13 101 13 [3,1,0,8,11,10,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340444 : Forces 13 101 13 [3,1,12,8,11,10,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step399341 : Forces 13 101 14 [3,1,0,8,11,10,5,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399342 : Forces 13 101 14 [3,1,13,8,11,10,5,12,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399343 : Forces 13 101 14 [3,1,0,8,11,10,5,12,6,13,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step340445 : Forces 13 101 13 [3,1,0,8,11,10,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step399341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340446 : Forces 13 101 13 [3,1,0,8,11,10,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step244399 : Forces 13 101 12 [3,1,0,8,11,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340445⟩, True.intro⟩, step340446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340447 : Forces 13 101 13 [3,1,0,8,0,10,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340448 : Forces 13 101 13 [3,1,12,8,0,10,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340449 : Forces 13 101 13 [3,1,0,8,12,10,5,11,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step340450 : Forces 13 101 13 [3,1,0,8,0,10,5,11,6,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244400 : Forces 13 101 12 [3,1,0,8,0,10,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340448⟩, True.intro⟩, step340449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340451 : Forces 13 101 13 [3,1,0,8,0,10,5,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340452 : Forces 13 101 13 [3,1,12,8,0,10,5,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step340453 : Forces 13 101 13 [3,1,0,8,12,10,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step340454 : Forces 13 101 13 [3,1,0,8,0,10,5,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244401 : Forces 13 101 12 [3,1,0,8,0,10,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step340451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340452⟩, True.intro⟩, step340453⟩, True.intro⟩, True.intro⟩, step340454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160086 : Forces 13 101 11 [3,1,0,8,0,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244398⟩, True.intro⟩, step244399⟩, True.intro⟩, True.intro⟩, step244400⟩, True.intro⟩, step244401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244402 : Forces 13 101 12 [3,1,0,8,0,0,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244403 : Forces 13 101 12 [3,1,11,8,0,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340455 : Forces 13 101 13 [3,1,0,8,11,0,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340456 : Forces 13 101 13 [3,1,12,8,11,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step399344 : Forces 13 101 14 [3,1,0,8,11,12,5,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399345 : Forces 13 101 14 [3,1,13,8,11,12,5,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step399346 : Forces 13 101 14 [3,1,0,8,11,12,5,10,6,13,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step340457 : Forces 13 101 13 [3,1,0,8,11,12,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step399344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340458 : Forces 13 101 13 [3,1,0,8,11,0,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244404 : Forces 13 101 12 [3,1,0,8,11,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step340455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340456⟩, True.intro⟩, True.intro⟩, step340457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244405 : Forces 13 101 12 [3,1,0,8,0,11,5,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244406 : Forces 13 101 12 [3,1,0,8,0,0,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160087 : Forces 13 101 11 [3,1,0,8,0,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step244402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244403⟩, True.intro⟩, step244404⟩, step244405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244407 : Forces 13 101 12 [3,1,0,8,0,0,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244408 : Forces 13 101 12 [3,1,11,8,0,0,5,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step244409 : Forces 13 101 12 [3,1,0,8,11,0,5,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step244410 : Forces 13 101 12 [3,1,0,8,0,11,5,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244411 : Forces 13 101 12 [3,1,0,8,0,0,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160088 : Forces 13 101 11 [3,1,0,8,0,0,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step244407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244408⟩, True.intro⟩, step244409⟩, step244410⟩, True.intro⟩, step244411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95607 : Forces 13 101 10 [3,1,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step160083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160084⟩, True.intro⟩, step160085⟩, step160086⟩, True.intro⟩, step160087⟩, True.intro⟩, step160088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46614 : Forces 13 101 9 [3,1,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95607
  decide +kernel

theorem step160089 : Forces 13 101 11 [3,1,0,0,8,0,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step340459 : Forces 13 101 13 [3,1,10,0,8,0,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step340460 : Forces 13 101 13 [3,1,10,12,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step399347 : Forces 13 101 14 [3,1,10,0,8,12,5,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step399348 : Forces 13 101 14 [3,1,10,13,8,12,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step443677 : Forces 13 101 16 [3,1,10,0,8,12,5,13,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443678 : Forces 13 101 16 [3,1,10,15,8,12,5,13,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step443679 : Forces 13 101 16 [3,1,10,0,8,12,5,13,6,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step430360 : Forces 13 101 15 [3,1,10,0,8,12,5,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step443677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399349 : Forces 13 101 14 [3,1,10,0,8,12,5,13,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step430360
  decide +kernel

theorem step399350 : Forces 13 101 14 [3,1,10,0,8,12,5,0,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step340461 : Forces 13 101 13 [3,1,10,0,8,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step399347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399349⟩, True.intro⟩, step399350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399351 : Forces 13 101 14 [3,1,10,0,8,0,5,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step399352 : Forces 13 101 14 [3,1,10,13,8,0,5,12,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399353 : Forces 13 101 14 [3,1,10,0,8,13,5,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step399354 : Forces 13 101 14 [3,1,10,0,8,0,5,12,6,13,7,2] [] Required := by
  refine priced 5 [(1,p 0x44731458841842082102)] ?_
  decide +kernel

theorem step340462 : Forces 13 101 13 [3,1,10,0,8,0,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step399351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399352⟩, True.intro⟩, step399353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340463 : Forces 13 101 13 [3,1,10,0,8,0,5,0,6,12,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step244412 : Forces 13 101 12 [3,1,10,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step340460⟩, True.intro⟩, step340461⟩, True.intro⟩, step340462⟩, True.intro⟩, step340463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160090 : Forces 13 101 11 [3,1,10,0,8,0,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step244412
  decide +kernel

theorem step244413 : Forces 13 101 12 [3,1,0,10,8,0,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244414 : Forces 13 101 12 [3,1,11,10,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step340464 : Forces 13 101 13 [3,1,0,10,8,11,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340465 : Forces 13 101 13 [3,1,12,10,8,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340466 : Forces 13 101 13 [3,1,0,10,8,11,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340467 : Forces 13 101 13 [3,1,0,10,8,11,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step244415 : Forces 13 101 12 [3,1,0,10,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340466⟩, True.intro⟩, step340467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340468 : Forces 13 101 13 [3,1,0,10,8,0,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340469 : Forces 13 101 13 [3,1,12,10,8,0,5,11,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step340470 : Forces 13 101 13 [3,1,0,10,8,12,5,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step340471 : Forces 13 101 13 [3,1,0,10,8,0,5,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step244416 : Forces 13 101 12 [3,1,0,10,8,0,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340469⟩, True.intro⟩, True.intro⟩, step340470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244417 : Forces 13 101 12 [3,1,0,10,8,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step160091 : Forces 13 101 11 [3,1,0,10,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244414⟩, True.intro⟩, True.intro⟩, step244415⟩, True.intro⟩, step244416⟩, True.intro⟩, step244417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244418 : Forces 13 101 12 [3,1,0,0,8,10,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244419 : Forces 13 101 12 [3,1,11,0,8,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340472 : Forces 13 101 13 [3,1,0,11,8,10,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340473 : Forces 13 101 13 [3,1,12,11,8,10,5,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step340474 : Forces 13 101 13 [3,1,0,11,8,10,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step340475 : Forces 13 101 13 [3,1,0,11,8,10,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step244420 : Forces 13 101 12 [3,1,0,11,8,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340474⟩, True.intro⟩, step340475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340476 : Forces 13 101 13 [3,1,0,0,8,10,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340477 : Forces 13 101 13 [3,1,12,0,8,10,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340478 : Forces 13 101 13 [3,1,0,12,8,10,5,11,6,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340479 : Forces 13 101 13 [3,1,0,0,8,10,5,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step244421 : Forces 13 101 12 [3,1,0,0,8,10,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340477⟩, step340478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244422 : Forces 13 101 12 [3,1,0,0,8,10,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step160092 : Forces 13 101 11 [3,1,0,0,8,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244419⟩, step244420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244421⟩, True.intro⟩, step244422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244423 : Forces 13 101 12 [3,1,0,0,8,0,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244424 : Forces 13 101 12 [3,1,11,0,8,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340480 : Forces 13 101 13 [3,1,0,11,8,0,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340481 : Forces 13 101 13 [3,1,12,11,8,0,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step340482 : Forces 13 101 13 [3,1,0,11,8,12,5,10,6,0,7,2] [] Required := by
  refine priced 28 [(2,p 0xc98a48c520528e2c518828c2),(1,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step340483 : Forces 13 101 13 [3,1,0,11,8,0,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244425 : Forces 13 101 12 [3,1,0,11,8,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step340480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340481⟩, True.intro⟩, True.intro⟩, step340482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244426 : Forces 13 101 12 [3,1,0,0,8,11,5,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244427 : Forces 13 101 12 [3,1,0,0,8,0,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160093 : Forces 13 101 11 [3,1,0,0,8,0,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step244423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244424⟩, step244425⟩, True.intro⟩, step244426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244428 : Forces 13 101 12 [3,1,0,0,8,0,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244429 : Forces 13 101 12 [3,1,11,0,8,0,5,0,6,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step244430 : Forces 13 101 12 [3,1,0,11,8,0,5,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step244431 : Forces 13 101 12 [3,1,0,0,8,11,5,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step244432 : Forces 13 101 12 [3,1,0,0,8,0,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160094 : Forces 13 101 11 [3,1,0,0,8,0,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step244428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244429⟩, step244430⟩, True.intro⟩, step244431⟩, True.intro⟩, step244432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95608 : Forces 13 101 10 [3,1,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step160089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160090⟩, step160091⟩, True.intro⟩, step160092⟩, True.intro⟩, step160093⟩, True.intro⟩, step160094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46615 : Forces 13 101 9 [3,1,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95608
  decide +kernel

theorem step160095 : Forces 13 101 11 [3,1,0,0,0,8,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step160096 : Forces 13 101 11 [3,1,10,0,0,8,5,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step244433 : Forces 13 101 12 [3,1,0,10,0,8,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244434 : Forces 13 101 12 [3,1,11,10,0,8,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step340484 : Forces 13 101 13 [3,1,0,10,11,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340485 : Forces 13 101 13 [3,1,12,10,11,8,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step430361 : Forces 13 101 15 [3,1,0,10,11,8,5,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430362 : Forces 13 101 15 [3,1,14,10,11,8,5,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step430363 : Forces 13 101 15 [3,1,0,10,11,8,5,12,6,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step399355 : Forces 13 101 14 [3,1,0,10,11,8,5,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step430361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340486 : Forces 13 101 13 [3,1,0,10,11,8,5,12,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step399355
  decide +kernel

theorem step340487 : Forces 13 101 13 [3,1,0,10,11,8,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step244435 : Forces 13 101 12 [3,1,0,10,11,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340486⟩, True.intro⟩, step340487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340488 : Forces 13 101 13 [3,1,0,10,0,8,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340489 : Forces 13 101 13 [3,1,12,10,0,8,5,11,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step340490 : Forces 13 101 13 [3,1,0,10,12,8,5,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step340491 : Forces 13 101 13 [3,1,0,10,0,8,5,11,6,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244436 : Forces 13 101 12 [3,1,0,10,0,8,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340489⟩, True.intro⟩, step340490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340492 : Forces 13 101 13 [3,1,0,10,0,8,5,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340493 : Forces 13 101 13 [3,1,12,10,0,8,5,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step340494 : Forces 13 101 13 [3,1,0,10,12,8,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step340495 : Forces 13 101 13 [3,1,0,10,0,8,5,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244437 : Forces 13 101 12 [3,1,0,10,0,8,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step340492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340493⟩, True.intro⟩, step340494⟩, True.intro⟩, True.intro⟩, step340495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160097 : Forces 13 101 11 [3,1,0,10,0,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244434⟩, True.intro⟩, step244435⟩, True.intro⟩, True.intro⟩, step244436⟩, True.intro⟩, step244437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244438 : Forces 13 101 12 [3,1,0,0,10,8,5,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step430364 : Forces 13 101 15 [3,1,11,0,10,8,5,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step449015 : Forces 13 101 17 [3,1,11,14,10,8,5,0,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449016 : Forces 13 101 17 [3,1,11,14,10,8,5,16,6,0,7,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step449017 : Forces 13 101 17 [3,1,11,14,10,8,5,0,6,16,7,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step443680 : Forces 13 101 16 [3,1,11,14,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step449015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449016⟩, True.intro⟩, step449017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430365 : Forces 13 101 15 [3,1,11,14,10,8,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443680
  decide +kernel

theorem step449018 : Forces 13 101 17 [3,1,11,0,10,8,5,14,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449019 : Forces 13 101 17 [3,1,11,16,10,8,5,14,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step449020 : Forces 13 101 17 [3,1,11,0,10,8,5,14,6,16,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step443681 : Forces 13 101 16 [3,1,11,0,10,8,5,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step449018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430366 : Forces 13 101 15 [3,1,11,0,10,8,5,14,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443681
  decide +kernel

theorem step430367 : Forces 13 101 15 [3,1,11,0,10,8,5,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step399356 : Forces 13 101 14 [3,1,11,0,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step430364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430366⟩, True.intro⟩, step430367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340496 : Forces 13 101 13 [3,1,11,0,10,8,5,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step399356
  decide +kernel

theorem step244439 : Forces 13 101 12 [3,1,11,0,10,8,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step340496
  decide +kernel

theorem step340497 : Forces 13 101 13 [3,1,0,11,10,8,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340498 : Forces 13 101 13 [3,1,12,11,10,8,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step340499 : Forces 13 101 13 [3,1,0,11,10,8,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step340500 : Forces 13 101 13 [3,1,0,11,10,8,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step244440 : Forces 13 101 12 [3,1,0,11,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step340497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340499⟩, True.intro⟩, step340500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340501 : Forces 13 101 13 [3,1,0,0,10,8,5,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340502 : Forces 13 101 13 [3,1,12,0,10,8,5,11,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340503 : Forces 13 101 13 [3,1,0,12,10,8,5,11,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step340504 : Forces 13 101 13 [3,1,0,0,10,8,5,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step244441 : Forces 13 101 12 [3,1,0,0,10,8,5,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step340501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340502⟩, step340503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244442 : Forces 13 101 12 [3,1,0,0,10,8,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step160098 : Forces 13 101 11 [3,1,0,0,10,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step244438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244439⟩, step244440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244441⟩, True.intro⟩, step244442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244443 : Forces 13 101 12 [3,1,0,0,0,8,5,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244444 : Forces 13 101 12 [3,1,11,0,0,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340505 : Forces 13 101 13 [3,1,0,11,0,8,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340506 : Forces 13 101 13 [3,1,12,11,0,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step340507 : Forces 13 101 13 [3,1,0,11,12,8,5,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step340508 : Forces 13 101 13 [3,1,0,11,0,8,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244445 : Forces 13 101 12 [3,1,0,11,0,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step340505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340506⟩, True.intro⟩, step340507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340509 : Forces 13 101 13 [3,1,0,0,11,8,5,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340510 : Forces 13 101 13 [3,1,12,0,11,8,5,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step340511 : Forces 13 101 13 [3,1,0,12,11,8,5,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step340512 : Forces 13 101 13 [3,1,0,0,11,8,5,10,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step244446 : Forces 13 101 12 [3,1,0,0,11,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step340509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340510⟩, step340511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244447 : Forces 13 101 12 [3,1,0,0,0,8,5,10,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step160099 : Forces 13 101 11 [3,1,0,0,0,8,5,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step244443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244444⟩, step244445⟩, step244446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244448 : Forces 13 101 12 [3,1,0,0,0,8,5,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step244449 : Forces 13 101 12 [3,1,11,0,0,8,5,0,6,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step244450 : Forces 13 101 12 [3,1,0,11,0,8,5,0,6,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step244451 : Forces 13 101 12 [3,1,0,0,11,8,5,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step244452 : Forces 13 101 12 [3,1,0,0,0,8,5,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160100 : Forces 13 101 11 [3,1,0,0,0,8,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step244448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244449⟩, step244450⟩, step244451⟩, True.intro⟩, True.intro⟩, step244452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95609 : Forces 13 101 10 [3,1,0,0,0,8,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step160095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160096⟩, step160097⟩, step160098⟩, True.intro⟩, True.intro⟩, step160099⟩, True.intro⟩, step160100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46616 : Forces 13 101 9 [3,1,0,0,0,8,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95609
  decide +kernel

theorem step160101 : Forces 13 101 11 [3,1,0,0,0,0,5,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step160102 : Forces 13 101 11 [3,1,10,0,0,0,5,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step244453 : Forces 13 101 12 [3,1,0,10,0,0,5,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244454 : Forces 13 101 12 [3,1,11,10,0,0,5,8,6,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a48a5207962948),(7142,p 0x1a294a)] ?_
  decide +kernel

theorem step244455 : Forces 13 101 12 [3,1,0,10,11,0,5,8,6,0,7,2] [] Required := by
  refine priced 9998 [(238,p 0xc98a48c520628e4c931439882c518828c2),(476,p 0xc98a48c520528e4c931439882c518828c2),(238,p 0xc98a48c520528e4c831439882c518828c2),(715,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step340513 : Forces 13 101 13 [3,1,0,10,0,11,5,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340514 : Forces 13 101 13 [3,1,12,10,0,11,5,8,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340515 : Forces 13 101 13 [3,1,0,10,12,11,5,8,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step340516 : Forces 13 101 13 [3,1,0,10,0,11,5,8,6,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step244456 : Forces 13 101 12 [3,1,0,10,0,11,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step340513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340514⟩, True.intro⟩, step340515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244457 : Forces 13 101 12 [3,1,0,10,0,0,5,8,6,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160103 : Forces 13 101 11 [3,1,0,10,0,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step244453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244454⟩, True.intro⟩, step244455⟩, step244456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160104 : Forces 13 101 11 [3,1,0,0,10,0,5,8,6,0,7,2] [] Required := by
  refine priced 10001 [(130,p 0x19314918a40b51c992629134618828c2),(779,p 0x19314918a40b51c992628f2c518828c2),(520,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step160105 : Forces 13 101 11 [3,1,0,0,0,10,5,8,6,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c5205a8e4cf2c518828c2),(834,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step160106 : Forces 13 101 11 [3,1,0,0,0,0,5,8,6,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step95610 : Forces 13 101 10 [3,1,0,0,0,0,5,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step160101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160102⟩, step160103⟩, step160104⟩, step160105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46617 : Forces 13 101 9 [3,1,0,0,0,0,5,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95610
  decide +kernel

theorem step46618 : Forces 13 101 9 [3,1,0,0,0,0,5,0,6,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20386 : Forces 13 101 8 [3,1,0,0,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step46612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46613⟩, step46614⟩, step46615⟩, step46616⟩, True.intro⟩, step46617⟩, True.intro⟩, step46618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20387 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20388 : Forces 13 101 8 [3,1,7,0,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0xc98b51954a41c8a268a41852082902),(333,p 0xc98b51954941c89e58841842082102),(333,p 0xc98b5154c841c89e58841842082102),(667,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

end Pure13L101
