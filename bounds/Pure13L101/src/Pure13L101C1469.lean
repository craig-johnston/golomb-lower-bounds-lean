import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40656 : Forces 13 101 9 [1,0,0,7,0,0,5,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step145423 : Forces 13 101 11 [1,8,0,7,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step224344 : Forces 13 101 12 [1,8,10,7,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step224345 : Forces 13 101 12 [1,8,10,7,11,0,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step317775 : Forces 13 101 13 [1,8,10,7,0,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317776 : Forces 13 101 13 [1,8,10,7,12,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317777 : Forces 13 101 13 [1,8,10,7,0,11,5,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step317778 : Forces 13 101 13 [1,8,10,7,0,11,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224346 : Forces 13 101 12 [1,8,10,7,0,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317776⟩, True.intro⟩, True.intro⟩, step317777⟩, True.intro⟩, step317778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224347 : Forces 13 101 12 [1,8,10,7,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step224348 : Forces 13 101 12 [1,8,10,7,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step145424 : Forces 13 101 11 [1,8,10,7,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224345⟩, step224346⟩, True.intro⟩, step224347⟩, True.intro⟩, step224348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224349 : Forces 13 101 12 [1,8,0,7,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317779 : Forces 13 101 13 [1,8,11,7,10,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317780 : Forces 13 101 13 [1,8,11,7,10,12,5,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317781 : Forces 13 101 13 [1,8,11,7,10,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step317782 : Forces 13 101 13 [1,8,11,7,10,0,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224350 : Forces 13 101 12 [1,8,11,7,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317780⟩, True.intro⟩, step317781⟩, True.intro⟩, step317782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317783 : Forces 13 101 13 [1,8,0,7,10,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317784 : Forces 13 101 13 [1,8,12,7,10,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step317785 : Forces 13 101 13 [1,8,0,7,10,11,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step317786 : Forces 13 101 13 [1,8,0,7,10,11,5,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224351 : Forces 13 101 12 [1,8,0,7,10,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317785⟩, True.intro⟩, step317786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317787 : Forces 13 101 13 [1,8,0,7,10,0,5,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step317788 : Forces 13 101 13 [1,8,12,7,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step317789 : Forces 13 101 13 [1,8,0,7,10,12,5,11,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317790 : Forces 13 101 13 [1,8,0,7,10,0,5,11,3,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step224352 : Forces 13 101 12 [1,8,0,7,10,0,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317788⟩, True.intro⟩, True.intro⟩, step317789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224353 : Forces 13 101 12 [1,8,0,7,10,0,5,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step145425 : Forces 13 101 11 [1,8,0,7,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224350⟩, True.intro⟩, True.intro⟩, step224351⟩, True.intro⟩, step224352⟩, True.intro⟩, step224353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224354 : Forces 13 101 12 [1,8,0,7,0,10,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317791 : Forces 13 101 13 [1,8,11,7,0,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317792 : Forces 13 101 13 [1,8,11,7,12,10,5,0,3,0,4,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step317793 : Forces 13 101 13 [1,8,11,7,0,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317794 : Forces 13 101 13 [1,8,11,7,0,10,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224355 : Forces 13 101 12 [1,8,11,7,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317792⟩, True.intro⟩, True.intro⟩, step317793⟩, True.intro⟩, step317794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317795 : Forces 13 101 13 [1,8,0,7,11,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317796 : Forces 13 101 13 [1,8,12,7,11,10,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step317797 : Forces 13 101 13 [1,8,0,7,11,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317798 : Forces 13 101 13 [1,8,0,7,11,10,5,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step224356 : Forces 13 101 12 [1,8,0,7,11,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317797⟩, True.intro⟩, step317798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317799 : Forces 13 101 13 [1,8,0,7,0,10,5,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317800 : Forces 13 101 13 [1,8,12,7,0,10,5,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step317801 : Forces 13 101 13 [1,8,0,7,12,10,5,11,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step317802 : Forces 13 101 13 [1,8,0,7,0,10,5,11,3,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step224357 : Forces 13 101 12 [1,8,0,7,0,10,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317800⟩, True.intro⟩, step317801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224358 : Forces 13 101 12 [1,8,0,7,0,10,5,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145426 : Forces 13 101 11 [1,8,0,7,0,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224355⟩, True.intro⟩, step224356⟩, True.intro⟩, True.intro⟩, step224357⟩, True.intro⟩, step224358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224359 : Forces 13 101 12 [1,8,0,7,0,0,5,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step224360 : Forces 13 101 12 [1,8,11,7,0,0,5,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step224361 : Forces 13 101 12 [1,8,0,7,11,0,5,10,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step317803 : Forces 13 101 13 [1,8,0,7,0,11,5,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step423604 : Forces 13 101 15 [1,8,12,7,0,11,5,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step423605 : Forces 13 101 15 [1,8,12,7,14,11,5,10,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step423606 : Forces 13 101 15 [1,8,12,7,0,11,5,10,3,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step386804 : Forces 13 101 14 [1,8,12,7,0,11,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317804 : Forces 13 101 13 [1,8,12,7,0,11,5,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386804
  decide +kernel

theorem step317805 : Forces 13 101 13 [1,8,0,7,12,11,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e34518828c2),(294,p 0xc98a48c520628e2c518828c2),(294,p 0xc98a48c520528e2c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step317806 : Forces 13 101 13 [1,8,0,7,0,11,5,10,3,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step224362 : Forces 13 101 12 [1,8,0,7,0,11,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317804⟩, True.intro⟩, step317805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224363 : Forces 13 101 12 [1,8,0,7,0,0,5,10,3,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step145427 : Forces 13 101 11 [1,8,0,7,0,0,5,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224360⟩, True.intro⟩, step224361⟩, step224362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145428 : Forces 13 101 11 [1,8,0,7,0,0,5,0,3,10,4,2] [] Required := by
  refine priced 10003 [(571,p 0x64a41c99e39482c418820c2),(858,p 0x54941c79e39482c418820c2)] ?_
  decide +kernel

theorem step84371 : Forces 13 101 10 [1,8,0,7,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145424⟩, True.intro⟩, step145425⟩, step145426⟩, True.intro⟩, step145427⟩, True.intro⟩, step145428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40657 : Forces 13 101 9 [1,8,0,7,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84371
  decide +kernel

theorem step84372 : Forces 13 101 10 [1,0,8,7,0,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step224364 : Forces 13 101 12 [1,9,8,7,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step224365 : Forces 13 101 12 [1,9,8,7,11,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step224366 : Forces 13 101 12 [1,9,8,7,0,11,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step317807 : Forces 13 101 13 [1,9,8,7,0,0,5,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step317808 : Forces 13 101 13 [1,9,8,7,12,0,5,11,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step317809 : Forces 13 101 13 [1,9,8,7,0,12,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step317810 : Forces 13 101 13 [1,9,8,7,0,0,5,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224367 : Forces 13 101 12 [1,9,8,7,0,0,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317808⟩, step317809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224368 : Forces 13 101 12 [1,9,8,7,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145429 : Forces 13 101 11 [1,9,8,7,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224365⟩, step224366⟩, True.intro⟩, step224367⟩, True.intro⟩, step224368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84373 : Forces 13 101 10 [1,9,8,7,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145429
  decide +kernel

theorem step84374 : Forces 13 101 10 [1,0,8,7,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84375 : Forces 13 101 10 [1,0,8,7,0,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step84376 : Forces 13 101 10 [1,0,8,7,0,0,5,9,3,0,4,2] [] Required := by
  refine priced 5002 [(326,p 0x19314918a40c51c9a639481ca3162882),(109,p 0x19314918a40a51c99e294814a3122082),(217,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step84377 : Forces 13 101 10 [1,0,8,7,0,0,5,0,3,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step40658 : Forces 13 101 9 [1,0,8,7,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84373⟩, True.intro⟩, True.intro⟩, step84374⟩, step84375⟩, True.intro⟩, step84376⟩, True.intro⟩, step84377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84378 : Forces 13 101 10 [1,0,0,7,8,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step224369 : Forces 13 101 12 [1,9,0,7,8,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317811 : Forces 13 101 13 [1,9,11,7,8,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317812 : Forces 13 101 13 [1,9,11,7,8,12,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step317813 : Forces 13 101 13 [1,9,11,7,8,0,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317814 : Forces 13 101 13 [1,9,11,7,8,0,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224370 : Forces 13 101 12 [1,9,11,7,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317812⟩, True.intro⟩, step317813⟩, True.intro⟩, step317814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317815 : Forces 13 101 13 [1,9,0,7,8,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317816 : Forces 13 101 13 [1,9,12,7,8,11,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step317817 : Forces 13 101 13 [1,9,0,7,8,11,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317818 : Forces 13 101 13 [1,9,0,7,8,11,5,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224371 : Forces 13 101 12 [1,9,0,7,8,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317817⟩, True.intro⟩, step317818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224372 : Forces 13 101 12 [1,9,0,7,8,0,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314398834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step224373 : Forces 13 101 12 [1,9,0,7,8,0,5,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145430 : Forces 13 101 11 [1,9,0,7,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224370⟩, True.intro⟩, True.intro⟩, step224371⟩, True.intro⟩, step224372⟩, True.intro⟩, step224373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84379 : Forces 13 101 10 [1,9,0,7,8,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145430
  decide +kernel

theorem step84380 : Forces 13 101 10 [1,0,9,7,8,0,5,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84381 : Forces 13 101 10 [1,0,0,7,8,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(118,p 0x19314932620e290612828941079a3082),(1176,p 0x64c52499283894185922082),(235,p 0x3262924c941c38a1082)] ?_
  decide +kernel

theorem step84382 : Forces 13 101 10 [1,0,0,7,8,0,5,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84383 : Forces 13 101 10 [1,0,0,7,8,0,5,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step40659 : Forces 13 101 9 [1,0,0,7,8,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84379⟩, step84380⟩, True.intro⟩, True.intro⟩, step84381⟩, True.intro⟩, step84382⟩, True.intro⟩, step84383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40660 : Forces 13 101 9 [1,0,0,7,0,8,5,0,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c3c72905922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step40661 : Forces 13 101 9 [1,0,0,7,0,0,5,8,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a3934472906962882),(1,p 0x631838a1082)] ?_
  decide +kernel

theorem step40662 : Forces 13 101 9 [1,0,0,7,0,0,5,0,3,8,4,2] [] Required := by
  refine priced 16 [(1,p 0xc9483933c72906922082),(1,p 0x990838f34529048e1882),(1,p 0x990838f34529038e1882),(1,p 0xd2c529038a1082)] ?_
  decide +kernel

theorem step18357 : Forces 13 101 8 [1,0,0,7,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40657⟩, step40658⟩, True.intro⟩, step40659⟩, step40660⟩, True.intro⟩, step40661⟩, True.intro⟩, step40662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40663 : Forces 13 101 9 [1,0,0,0,7,0,5,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step145431 : Forces 13 101 11 [1,8,0,0,7,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step224374 : Forces 13 101 12 [1,8,10,0,7,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step224375 : Forces 13 101 12 [1,8,10,11,7,0,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step224376 : Forces 13 101 12 [1,8,10,0,7,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step224377 : Forces 13 101 12 [1,8,10,0,7,0,5,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step224378 : Forces 13 101 12 [1,8,10,0,7,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145432 : Forces 13 101 11 [1,8,10,0,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224375⟩, True.intro⟩, step224376⟩, True.intro⟩, step224377⟩, True.intro⟩, step224378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224379 : Forces 13 101 12 [1,8,0,10,7,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317819 : Forces 13 101 13 [1,8,11,10,7,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317820 : Forces 13 101 13 [1,8,11,10,7,12,5,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317821 : Forces 13 101 13 [1,8,11,10,7,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step317822 : Forces 13 101 13 [1,8,11,10,7,0,5,0,3,12,4,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step224380 : Forces 13 101 12 [1,8,11,10,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317820⟩, True.intro⟩, step317821⟩, True.intro⟩, step317822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317823 : Forces 13 101 13 [1,8,0,10,7,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386805 : Forces 13 101 14 [1,8,12,10,7,11,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386806 : Forces 13 101 14 [1,8,12,10,7,11,5,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386807 : Forces 13 101 14 [1,8,12,10,7,11,5,0,3,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step317824 : Forces 13 101 13 [1,8,12,10,7,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386806⟩, True.intro⟩, step386807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317825 : Forces 13 101 13 [1,8,0,10,7,11,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step317826 : Forces 13 101 13 [1,8,0,10,7,11,5,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step224381 : Forces 13 101 12 [1,8,0,10,7,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317825⟩, True.intro⟩, step317826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224382 : Forces 13 101 12 [1,8,0,10,7,0,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314398834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step224383 : Forces 13 101 12 [1,8,0,10,7,0,5,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step145433 : Forces 13 101 11 [1,8,0,10,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224380⟩, True.intro⟩, True.intro⟩, step224381⟩, True.intro⟩, step224382⟩, True.intro⟩, step224383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224384 : Forces 13 101 12 [1,8,0,0,7,10,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step317827 : Forces 13 101 13 [1,8,11,0,7,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317828 : Forces 13 101 13 [1,8,11,12,7,10,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step317829 : Forces 13 101 13 [1,8,11,0,7,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317830 : Forces 13 101 13 [1,8,11,0,7,10,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step224385 : Forces 13 101 12 [1,8,11,0,7,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317829⟩, True.intro⟩, step317830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317831 : Forces 13 101 13 [1,8,0,11,7,10,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386808 : Forces 13 101 14 [1,8,12,11,7,10,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386809 : Forces 13 101 14 [1,8,12,11,7,10,5,13,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step386810 : Forces 13 101 14 [1,8,12,11,7,10,5,0,3,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step317832 : Forces 13 101 13 [1,8,12,11,7,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386809⟩, True.intro⟩, step386810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317833 : Forces 13 101 13 [1,8,0,11,7,10,5,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317834 : Forces 13 101 13 [1,8,0,11,7,10,5,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step224386 : Forces 13 101 12 [1,8,0,11,7,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317833⟩, True.intro⟩, step317834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224387 : Forces 13 101 12 [1,8,0,0,7,10,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step224388 : Forces 13 101 12 [1,8,0,0,7,10,5,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145434 : Forces 13 101 11 [1,8,0,0,7,10,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224385⟩, step224386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224387⟩, True.intro⟩, step224388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145435 : Forces 13 101 11 [1,8,0,0,7,0,5,10,3,0,4,2] [] Required := by
  refine priced 9998 [(167,p 0x19314918a40c51c99262933c618830c2),(666,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step145436 : Forces 13 101 11 [1,8,0,0,7,0,5,0,3,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84384 : Forces 13 101 10 [1,8,0,0,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145432⟩, step145433⟩, True.intro⟩, step145434⟩, True.intro⟩, step145435⟩, True.intro⟩, step145436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40664 : Forces 13 101 9 [1,8,0,0,7,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84384
  decide +kernel

theorem step84385 : Forces 13 101 10 [1,0,8,0,7,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step224389 : Forces 13 101 12 [1,9,8,0,7,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step224390 : Forces 13 101 12 [1,9,8,11,7,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step224391 : Forces 13 101 12 [1,9,8,0,7,11,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step224392 : Forces 13 101 12 [1,9,8,0,7,0,5,11,3,0,4,2] [] Required := by
  refine priced 34 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c520628e4c931478c41852082902),(1,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step224393 : Forces 13 101 12 [1,9,8,0,7,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145437 : Forces 13 101 11 [1,9,8,0,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224390⟩, True.intro⟩, step224391⟩, True.intro⟩, step224392⟩, True.intro⟩, step224393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84386 : Forces 13 101 10 [1,9,8,0,7,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145437
  decide +kernel

theorem step145438 : Forces 13 101 11 [1,0,8,9,7,0,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step317835 : Forces 13 101 13 [1,10,8,9,7,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317836 : Forces 13 101 13 [1,10,8,9,7,12,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step317837 : Forces 13 101 13 [1,10,8,9,7,0,5,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step317838 : Forces 13 101 13 [1,10,8,9,7,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224394 : Forces 13 101 12 [1,10,8,9,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317836⟩, True.intro⟩, step317837⟩, True.intro⟩, step317838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145439 : Forces 13 101 11 [1,10,8,9,7,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224394
  decide +kernel

theorem step145440 : Forces 13 101 11 [1,0,8,9,7,10,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step145441 : Forces 13 101 11 [1,0,8,9,7,0,5,10,3,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441881cc3162882),(208,p 0x64c5246290314726418a1cc4162882)] ?_
  decide +kernel

theorem step145442 : Forces 13 101 11 [1,0,8,9,7,0,5,0,3,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step84387 : Forces 13 101 10 [1,0,8,9,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145440⟩, True.intro⟩, step145441⟩, True.intro⟩, step145442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145443 : Forces 13 101 11 [1,0,8,0,7,9,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step317839 : Forces 13 101 13 [1,10,8,0,7,9,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317840 : Forces 13 101 13 [1,10,8,12,7,9,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step317841 : Forces 13 101 13 [1,10,8,0,7,9,5,12,3,0,4,2] [] Required := by
  refine priced 10007 [(233,p 0x64c5246290314718a30b51499041872083902),(465,p 0x326292314818a38a51878e41852082902)] ?_
  decide +kernel

theorem step317842 : Forces 13 101 13 [1,10,8,0,7,9,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224395 : Forces 13 101 12 [1,10,8,0,7,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317841⟩, True.intro⟩, step317842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145444 : Forces 13 101 11 [1,10,8,0,7,9,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224395
  decide +kernel

theorem step145445 : Forces 13 101 11 [1,0,8,10,7,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c2105122082),(834,p 0x193149264a0e21060e1882)] ?_
  decide +kernel

theorem step145446 : Forces 13 101 11 [1,0,8,0,7,9,5,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145447 : Forces 13 101 11 [1,0,8,0,7,9,5,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step84388 : Forces 13 101 10 [1,0,8,0,7,9,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145444⟩, True.intro⟩, step145445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145446⟩, True.intro⟩, step145447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84389 : Forces 13 101 10 [1,0,8,0,7,0,5,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84390 : Forces 13 101 10 [1,0,8,0,7,0,5,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40665 : Forces 13 101 9 [1,0,8,0,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84386⟩, True.intro⟩, step84387⟩, True.intro⟩, step84388⟩, True.intro⟩, step84389⟩, True.intro⟩, step84390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84391 : Forces 13 101 10 [1,0,0,8,7,0,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step224396 : Forces 13 101 12 [1,9,0,8,7,0,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317843 : Forces 13 101 13 [1,9,11,8,7,0,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317844 : Forces 13 101 13 [1,9,11,8,7,12,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step317845 : Forces 13 101 13 [1,9,11,8,7,0,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317846 : Forces 13 101 13 [1,9,11,8,7,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step224397 : Forces 13 101 12 [1,9,11,8,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317844⟩, True.intro⟩, step317845⟩, True.intro⟩, step317846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317847 : Forces 13 101 13 [1,9,0,8,7,11,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317848 : Forces 13 101 13 [1,9,12,8,7,11,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317849 : Forces 13 101 13 [1,9,0,8,7,11,5,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317850 : Forces 13 101 13 [1,9,0,8,7,11,5,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step224398 : Forces 13 101 12 [1,9,0,8,7,11,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317849⟩, True.intro⟩, step317850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224399 : Forces 13 101 12 [1,9,0,8,7,0,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314398834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step224400 : Forces 13 101 12 [1,9,0,8,7,0,5,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145448 : Forces 13 101 11 [1,9,0,8,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224397⟩, True.intro⟩, True.intro⟩, step224398⟩, True.intro⟩, step224399⟩, True.intro⟩, step224400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84392 : Forces 13 101 10 [1,9,0,8,7,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145448
  decide +kernel

theorem step84393 : Forces 13 101 10 [1,0,9,8,7,0,5,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84394 : Forces 13 101 10 [1,0,0,8,7,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(204,p 0x19314932620e290612828941079a3082),(816,p 0x64c52499283894185922082),(409,p 0x3262924c941c48e1882)] ?_
  decide +kernel

theorem step84395 : Forces 13 101 10 [1,0,0,8,7,0,5,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84396 : Forces 13 101 10 [1,0,0,8,7,0,5,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step40666 : Forces 13 101 9 [1,0,0,8,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84392⟩, step84393⟩, True.intro⟩, True.intro⟩, step84394⟩, True.intro⟩, step84395⟩, True.intro⟩, step84396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84397 : Forces 13 101 10 [1,0,0,0,7,8,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step224401 : Forces 13 101 12 [1,9,0,0,7,8,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224402 : Forces 13 101 12 [1,9,11,0,7,8,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step317851 : Forces 13 101 13 [1,9,0,11,7,8,5,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317852 : Forces 13 101 13 [1,9,12,11,7,8,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317853 : Forces 13 101 13 [1,9,0,11,7,8,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317854 : Forces 13 101 13 [1,9,0,11,7,8,5,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step224403 : Forces 13 101 12 [1,9,0,11,7,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317853⟩, True.intro⟩, step317854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224404 : Forces 13 101 12 [1,9,0,0,7,8,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step224405 : Forces 13 101 12 [1,9,0,0,7,8,5,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145449 : Forces 13 101 11 [1,9,0,0,7,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224402⟩, step224403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224404⟩, True.intro⟩, step224405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84398 : Forces 13 101 10 [1,9,0,0,7,8,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145449
  decide +kernel

theorem step145450 : Forces 13 101 11 [1,0,9,0,7,8,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145451 : Forces 13 101 11 [1,10,9,0,7,8,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145452 : Forces 13 101 11 [1,0,9,10,7,8,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c2105122082),(834,p 0x193149264a0e21060e1882)] ?_
  decide +kernel

theorem step145453 : Forces 13 101 11 [1,0,9,0,7,8,5,10,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145454 : Forces 13 101 11 [1,0,9,0,7,8,5,0,3,10,4,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step84399 : Forces 13 101 10 [1,0,9,0,7,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145451⟩, True.intro⟩, step145452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145453⟩, True.intro⟩, step145454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84400 : Forces 13 101 10 [1,0,0,9,7,8,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(204,p 0x19314932620e290612828941079a3082),(816,p 0x64c52499283894185922082),(409,p 0x3262924c941c48e1882)] ?_
  decide +kernel

theorem step84401 : Forces 13 101 10 [1,0,0,0,7,8,5,9,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step84402 : Forces 13 101 10 [1,0,0,0,7,8,5,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40667 : Forces 13 101 9 [1,0,0,0,7,8,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84398⟩, step84399⟩, step84400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84401⟩, True.intro⟩, step84402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40668 : Forces 13 101 9 [1,0,0,0,7,0,5,8,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step40669 : Forces 13 101 9 [1,0,0,0,7,0,5,0,3,8,4,2] [] Required := by
  refine priced 10000 [(307,p 0xc96839324c51e7962882),(175,p 0xb9483911cc51e7962882),(44,p 0x990838f1cc51e58e1882),(1492,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step18358 : Forces 13 101 8 [1,0,0,0,7,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40664⟩, step40665⟩, step40666⟩, True.intro⟩, step40667⟩, True.intro⟩, step40668⟩, True.intro⟩, step40669⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
