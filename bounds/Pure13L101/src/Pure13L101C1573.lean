import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42260 : Forces 13 101 9 [1,0,0,4,0,0,7,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step149284 : Forces 13 101 11 [1,8,0,4,0,0,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227636 : Forces 13 101 12 [1,8,10,4,0,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step227637 : Forces 13 101 12 [1,8,10,4,11,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step227638 : Forces 13 101 12 [1,8,10,4,0,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step227639 : Forces 13 101 12 [1,8,10,4,0,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step227640 : Forces 13 101 12 [1,8,10,4,0,0,7,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149285 : Forces 13 101 11 [1,8,10,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227637⟩, step227638⟩, True.intro⟩, step227639⟩, True.intro⟩, step227640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227641 : Forces 13 101 12 [1,8,0,4,10,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227642 : Forces 13 101 12 [1,8,11,4,10,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step321000 : Forces 13 101 13 [1,8,0,4,10,11,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321001 : Forces 13 101 13 [1,8,12,4,10,11,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step321002 : Forces 13 101 13 [1,8,0,4,10,11,7,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step321003 : Forces 13 101 13 [1,8,0,4,10,11,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step227643 : Forces 13 101 12 [1,8,0,4,10,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step321000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321002⟩, True.intro⟩, step321003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321004 : Forces 13 101 13 [1,8,0,4,10,0,7,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321005 : Forces 13 101 13 [1,8,12,4,10,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step388859 : Forces 13 101 14 [1,8,0,4,10,12,7,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388860 : Forces 13 101 14 [1,8,13,4,10,12,7,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388861 : Forces 13 101 14 [1,8,0,4,10,12,7,11,6,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321006 : Forces 13 101 13 [1,8,0,4,10,12,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step388859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321007 : Forces 13 101 13 [1,8,0,4,10,0,7,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227644 : Forces 13 101 12 [1,8,0,4,10,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step321004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321005⟩, True.intro⟩, True.intro⟩, step321006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227645 : Forces 13 101 12 [1,8,0,4,10,0,7,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149286 : Forces 13 101 11 [1,8,0,4,10,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227642⟩, True.intro⟩, True.intro⟩, step227643⟩, True.intro⟩, step227644⟩, True.intro⟩, step227645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227646 : Forces 13 101 12 [1,8,0,4,0,10,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step321008 : Forces 13 101 13 [1,8,11,4,0,10,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step321009 : Forces 13 101 13 [1,8,11,4,12,10,7,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step321010 : Forces 13 101 13 [1,8,11,4,0,10,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step321011 : Forces 13 101 13 [1,8,11,4,0,10,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227647 : Forces 13 101 12 [1,8,11,4,0,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step321008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321009⟩, True.intro⟩, True.intro⟩, step321010⟩, True.intro⟩, step321011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321012 : Forces 13 101 13 [1,8,0,4,11,10,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321013 : Forces 13 101 13 [1,8,12,4,11,10,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step321014 : Forces 13 101 13 [1,8,0,4,11,10,7,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step321015 : Forces 13 101 13 [1,8,0,4,11,10,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227648 : Forces 13 101 12 [1,8,0,4,11,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step321012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321014⟩, True.intro⟩, step321015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227649 : Forces 13 101 12 [1,8,0,4,0,10,7,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227650 : Forces 13 101 12 [1,8,0,4,0,10,7,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step149287 : Forces 13 101 11 [1,8,0,4,0,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227647⟩, True.intro⟩, step227648⟩, True.intro⟩, True.intro⟩, step227649⟩, True.intro⟩, step227650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227651 : Forces 13 101 12 [1,8,0,4,0,0,7,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227652 : Forces 13 101 12 [1,8,11,4,0,0,7,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step321016 : Forces 13 101 13 [1,8,0,4,11,0,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321017 : Forces 13 101 13 [1,8,12,4,11,0,7,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step321018 : Forces 13 101 13 [1,8,0,4,11,12,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step321019 : Forces 13 101 13 [1,8,0,4,11,0,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227653 : Forces 13 101 12 [1,8,0,4,11,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step321016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321017⟩, True.intro⟩, True.intro⟩, step321018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321020 : Forces 13 101 13 [1,8,0,4,0,11,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321021 : Forces 13 101 13 [1,8,12,4,0,11,7,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step321022 : Forces 13 101 13 [1,8,0,4,12,11,7,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step321023 : Forces 13 101 13 [1,8,0,4,0,11,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227654 : Forces 13 101 12 [1,8,0,4,0,11,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step321020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321021⟩, True.intro⟩, step321022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227655 : Forces 13 101 12 [1,8,0,4,0,0,7,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149288 : Forces 13 101 11 [1,8,0,4,0,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step227651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227652⟩, True.intro⟩, step227653⟩, step227654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227656 : Forces 13 101 12 [1,8,0,4,0,0,7,0,6,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227657 : Forces 13 101 12 [1,8,11,4,0,0,7,0,6,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227658 : Forces 13 101 12 [1,8,0,4,11,0,7,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step321024 : Forces 13 101 13 [1,8,0,4,0,11,7,0,6,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step321025 : Forces 13 101 13 [1,8,12,4,0,11,7,0,6,10,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step321026 : Forces 13 101 13 [1,8,0,4,12,11,7,0,6,10,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step321027 : Forces 13 101 13 [1,8,0,4,0,11,7,12,6,10,3,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step227659 : Forces 13 101 12 [1,8,0,4,0,11,7,0,6,10,3,2] [] Required := by
  refine splitGap ?_ step321024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321025⟩, True.intro⟩, step321026⟩, True.intro⟩, True.intro⟩, step321027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227660 : Forces 13 101 12 [1,8,0,4,0,0,7,11,6,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149289 : Forces 13 101 11 [1,8,0,4,0,0,7,0,6,10,3,2] [] Required := by
  refine splitGap ?_ step227656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227657⟩, True.intro⟩, step227658⟩, step227659⟩, True.intro⟩, step227660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87432 : Forces 13 101 10 [1,8,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149285⟩, True.intro⟩, step149286⟩, step149287⟩, True.intro⟩, step149288⟩, True.intro⟩, step149289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42261 : Forces 13 101 9 [1,8,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87432
  decide +kernel

theorem step87433 : Forces 13 101 10 [1,0,8,4,0,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step87434 : Forces 13 101 10 [1,9,8,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e4cf1ca40c51852882942),(3,p 0x64c52499283913462902946),(1,p 0x8420318c),(2,p 0x4210)] ?_
  decide +kernel

theorem step87435 : Forces 13 101 10 [1,0,8,4,9,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87436 : Forces 13 101 10 [1,0,8,4,0,9,7,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step149290 : Forces 13 101 11 [1,0,8,4,0,0,7,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149291 : Forces 13 101 11 [1,10,8,4,0,0,7,9,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149292 : Forces 13 101 11 [1,0,8,4,10,0,7,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step149293 : Forces 13 101 11 [1,0,8,4,0,10,7,9,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step149294 : Forces 13 101 11 [1,0,8,4,0,0,7,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87437 : Forces 13 101 10 [1,0,8,4,0,0,7,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step149290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149291⟩, True.intro⟩, True.intro⟩, step149292⟩, step149293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87438 : Forces 13 101 10 [1,0,8,4,0,0,7,0,6,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42262 : Forces 13 101 9 [1,0,8,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87434⟩, True.intro⟩, True.intro⟩, step87435⟩, step87436⟩, True.intro⟩, step87437⟩, True.intro⟩, step87438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87439 : Forces 13 101 10 [1,0,0,4,8,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step227661 : Forces 13 101 12 [1,9,0,4,8,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227662 : Forces 13 101 12 [1,9,11,4,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step388862 : Forces 13 101 14 [1,9,0,4,8,11,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388863 : Forces 13 101 14 [1,9,13,4,8,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step388864 : Forces 13 101 14 [1,9,0,4,8,11,7,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388865 : Forces 13 101 14 [1,9,0,4,8,11,7,0,6,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321028 : Forces 13 101 13 [1,9,0,4,8,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388864⟩, True.intro⟩, step388865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227663 : Forces 13 101 12 [1,9,0,4,8,11,7,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321028
  decide +kernel

theorem step388866 : Forces 13 101 14 [1,9,0,4,8,0,7,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388867 : Forces 13 101 14 [1,9,13,4,8,0,7,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388868 : Forces 13 101 14 [1,9,0,4,8,13,7,11,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step388869 : Forces 13 101 14 [1,9,0,4,8,0,7,11,6,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321029 : Forces 13 101 13 [1,9,0,4,8,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step388866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388867⟩, True.intro⟩, True.intro⟩, step388868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227664 : Forces 13 101 12 [1,9,0,4,8,0,7,11,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321029
  decide +kernel

theorem step388870 : Forces 13 101 14 [1,9,0,4,8,0,7,0,6,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388871 : Forces 13 101 14 [1,9,13,4,8,0,7,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 12 22 ?_
  decide +kernel

theorem step388872 : Forces 13 101 14 [1,9,0,4,8,13,7,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step388873 : Forces 13 101 14 [1,9,0,4,8,0,7,13,6,11,3,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step321030 : Forces 13 101 13 [1,9,0,4,8,0,7,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step388870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388871⟩, True.intro⟩, True.intro⟩, step388872⟩, True.intro⟩, step388873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227665 : Forces 13 101 12 [1,9,0,4,8,0,7,0,6,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321030
  decide +kernel

theorem step149295 : Forces 13 101 11 [1,9,0,4,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227662⟩, True.intro⟩, True.intro⟩, step227663⟩, True.intro⟩, step227664⟩, True.intro⟩, step227665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87440 : Forces 13 101 10 [1,9,0,4,8,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149295
  decide +kernel

theorem step87441 : Forces 13 101 10 [1,0,9,4,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87442 : Forces 13 101 10 [1,0,0,4,8,9,7,0,6,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87443 : Forces 13 101 10 [1,0,0,4,8,0,7,9,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87444 : Forces 13 101 10 [1,0,0,4,8,0,7,0,6,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42263 : Forces 13 101 9 [1,0,0,4,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87440⟩, step87441⟩, True.intro⟩, True.intro⟩, step87442⟩, True.intro⟩, step87443⟩, True.intro⟩, step87444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87445 : Forces 13 101 10 [1,0,0,4,0,8,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step227666 : Forces 13 101 12 [1,9,0,4,0,8,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step227667 : Forces 13 101 12 [1,9,11,4,0,8,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step227668 : Forces 13 101 12 [1,9,0,4,11,8,7,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step321031 : Forces 13 101 13 [1,9,0,4,0,8,7,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321032 : Forces 13 101 13 [1,9,12,4,0,8,7,11,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step321033 : Forces 13 101 13 [1,9,0,4,12,8,7,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step321034 : Forces 13 101 13 [1,9,0,4,0,8,7,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227669 : Forces 13 101 12 [1,9,0,4,0,8,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step321031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321032⟩, True.intro⟩, step321033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321035 : Forces 13 101 13 [1,9,0,4,0,8,7,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step321036 : Forces 13 101 13 [1,9,12,4,0,8,7,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step321037 : Forces 13 101 13 [1,9,0,4,12,8,7,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321038 : Forces 13 101 13 [1,9,0,4,0,8,7,12,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227670 : Forces 13 101 12 [1,9,0,4,0,8,7,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step321035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321036⟩, True.intro⟩, step321037⟩, True.intro⟩, True.intro⟩, step321038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149296 : Forces 13 101 11 [1,9,0,4,0,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227667⟩, True.intro⟩, step227668⟩, True.intro⟩, True.intro⟩, step227669⟩, True.intro⟩, step227670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87446 : Forces 13 101 10 [1,9,0,4,0,8,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149296
  decide +kernel

theorem step87447 : Forces 13 101 10 [1,0,9,4,0,8,7,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87448 : Forces 13 101 10 [1,0,0,4,9,8,7,0,6,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87449 : Forces 13 101 10 [1,0,0,4,0,8,7,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87450 : Forces 13 101 10 [1,0,0,4,0,8,7,0,6,9,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step42264 : Forces 13 101 9 [1,0,0,4,0,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87446⟩, step87447⟩, True.intro⟩, step87448⟩, True.intro⟩, True.intro⟩, step87449⟩, True.intro⟩, step87450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87451 : Forces 13 101 10 [1,0,0,4,0,0,7,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227671 : Forces 13 101 12 [1,9,0,4,0,0,7,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227672 : Forces 13 101 12 [1,9,11,4,0,0,7,8,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227673 : Forces 13 101 12 [1,9,0,4,11,0,7,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step321039 : Forces 13 101 13 [1,9,0,4,0,11,7,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321040 : Forces 13 101 13 [1,9,12,4,0,11,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step321041 : Forces 13 101 13 [1,9,0,4,12,11,7,8,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step321042 : Forces 13 101 13 [1,9,0,4,0,11,7,8,6,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227674 : Forces 13 101 12 [1,9,0,4,0,11,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step321039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321040⟩, True.intro⟩, step321041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227675 : Forces 13 101 12 [1,9,0,4,0,0,7,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149297 : Forces 13 101 11 [1,9,0,4,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step227671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227672⟩, True.intro⟩, step227673⟩, step227674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87452 : Forces 13 101 10 [1,9,0,4,0,0,7,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149297
  decide +kernel

theorem step149298 : Forces 13 101 11 [1,0,9,4,0,0,7,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step321043 : Forces 13 101 13 [1,10,9,4,0,0,7,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step321044 : Forces 13 101 13 [1,10,9,4,12,0,7,8,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c99062873103186)] ?_
  decide +kernel

theorem step321045 : Forces 13 101 13 [1,10,9,4,0,12,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step321046 : Forces 13 101 13 [1,10,9,4,0,0,7,8,6,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227676 : Forces 13 101 12 [1,10,9,4,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step321043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321044⟩, step321045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149299 : Forces 13 101 11 [1,10,9,4,0,0,7,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227676
  decide +kernel

theorem step149300 : Forces 13 101 11 [1,0,9,4,10,0,7,8,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step227677 : Forces 13 101 12 [1,0,9,4,0,10,7,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227678 : Forces 13 101 12 [1,11,9,4,0,10,7,8,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227679 : Forces 13 101 12 [1,0,9,4,11,10,7,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step227680 : Forces 13 101 12 [1,0,9,4,0,10,7,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149301 : Forces 13 101 11 [1,0,9,4,0,10,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step227677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227678⟩, True.intro⟩, True.intro⟩, step227679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149302 : Forces 13 101 11 [1,0,9,4,0,0,7,8,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87453 : Forces 13 101 10 [1,0,9,4,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step149298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149299⟩, True.intro⟩, True.intro⟩, step149300⟩, step149301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87454 : Forces 13 101 10 [1,0,0,4,9,0,7,8,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step149303 : Forces 13 101 11 [1,0,0,4,0,9,7,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step321047 : Forces 13 101 13 [1,10,0,4,0,9,7,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step321048 : Forces 13 101 13 [1,10,12,4,0,9,7,8,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step321049 : Forces 13 101 13 [1,10,0,4,12,9,7,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step321050 : Forces 13 101 13 [1,10,0,4,0,9,7,8,6,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227681 : Forces 13 101 12 [1,10,0,4,0,9,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step321047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321048⟩, True.intro⟩, step321049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149304 : Forces 13 101 11 [1,10,0,4,0,9,7,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227681
  decide +kernel

theorem step149305 : Forces 13 101 11 [1,0,10,4,0,9,7,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step149306 : Forces 13 101 11 [1,0,0,4,10,9,7,8,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step149307 : Forces 13 101 11 [1,0,0,4,0,9,7,8,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87455 : Forces 13 101 10 [1,0,0,4,0,9,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step149303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149304⟩, step149305⟩, True.intro⟩, step149306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87456 : Forces 13 101 10 [1,0,0,4,0,0,7,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42265 : Forces 13 101 9 [1,0,0,4,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step87451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87452⟩, step87453⟩, True.intro⟩, step87454⟩, step87455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42266 : Forces 13 101 9 [1,0,0,4,0,0,7,0,6,8,3,2] [] Required := by
  refine priced 9999 [(645,p 0xc9483933c72905922082),(484,p 0xa92838f3c72905922082),(161,p 0x992838f3452905922082),(484,p 0x10840f34529048a1082)] ?_
  decide +kernel

theorem step19119 : Forces 13 101 8 [1,0,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42261⟩, step42262⟩, True.intro⟩, step42263⟩, step42264⟩, True.intro⟩, step42265⟩, True.intro⟩, step42266⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
