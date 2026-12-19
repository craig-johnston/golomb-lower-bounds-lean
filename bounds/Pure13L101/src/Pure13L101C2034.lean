import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97158 : Forces 13 101 10 [4,1,0,3,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97159 : Forces 13 101 10 [4,1,9,3,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step97160 : Forces 13 101 10 [4,1,0,3,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step162908 : Forces 13 101 11 [4,1,0,3,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162909 : Forces 13 101 11 [4,1,10,3,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step162910 : Forces 13 101 11 [4,1,0,3,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249434 : Forces 13 101 12 [4,1,0,3,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249435 : Forces 13 101 12 [4,1,11,3,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step249436 : Forces 13 101 12 [4,1,0,3,11,9,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x32c98940949c4a4c34618830c2),(667,p 0x32c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step346546 : Forces 13 101 13 [4,1,0,3,0,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346547 : Forces 13 101 13 [4,1,12,3,0,9,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step346548 : Forces 13 101 13 [4,1,0,3,12,9,10,7,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346549 : Forces 13 101 13 [4,1,0,3,0,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249437 : Forces 13 101 12 [4,1,0,3,0,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step346546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346547⟩, True.intro⟩, step346548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249438 : Forces 13 101 12 [4,1,0,3,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step162911 : Forces 13 101 11 [4,1,0,3,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249435⟩, True.intro⟩, step249436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249437⟩, step249438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249439 : Forces 13 101 12 [4,1,0,3,0,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249440 : Forces 13 101 12 [4,1,11,3,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step249441 : Forces 13 101 12 [4,1,0,3,11,9,0,7,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step346550 : Forces 13 101 13 [4,1,0,3,0,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346551 : Forces 13 101 13 [4,1,12,3,0,9,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346552 : Forces 13 101 13 [4,1,0,3,12,9,11,7,10,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346553 : Forces 13 101 13 [4,1,0,3,0,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step249442 : Forces 13 101 12 [4,1,0,3,0,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step346550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346551⟩, True.intro⟩, step346552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249443 : Forces 13 101 12 [4,1,0,3,0,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162912 : Forces 13 101 11 [4,1,0,3,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249440⟩, True.intro⟩, step249441⟩, True.intro⟩, step249442⟩, True.intro⟩, True.intro⟩, step249443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249444 : Forces 13 101 12 [4,1,0,3,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249445 : Forces 13 101 12 [4,1,11,3,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step249446 : Forces 13 101 12 [4,1,0,3,11,9,0,7,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step249447 : Forces 13 101 12 [4,1,0,3,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step249448 : Forces 13 101 12 [4,1,0,3,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162913 : Forces 13 101 11 [4,1,0,3,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step249444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249445⟩, True.intro⟩, step249446⟩, True.intro⟩, step249447⟩, True.intro⟩, step249448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97161 : Forces 13 101 10 [4,1,0,3,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step162908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162909⟩, True.intro⟩, step162910⟩, True.intro⟩, step162911⟩, True.intro⟩, step162912⟩, step162913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162914 : Forces 13 101 11 [4,1,0,3,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162915 : Forces 13 101 11 [4,1,10,3,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step162916 : Forces 13 101 11 [4,1,0,3,10,0,9,7,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step249449 : Forces 13 101 12 [4,1,0,3,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249450 : Forces 13 101 12 [4,1,11,3,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249451 : Forces 13 101 12 [4,1,0,3,11,10,9,7,0,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940a49c4a4c34618830c2),(1,p 0x32c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step346554 : Forces 13 101 13 [4,1,0,3,0,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346555 : Forces 13 101 13 [4,1,12,3,0,10,9,7,11,0,6,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step346556 : Forces 13 101 13 [4,1,0,3,12,10,9,7,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step346557 : Forces 13 101 13 [4,1,0,3,0,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249452 : Forces 13 101 12 [4,1,0,3,0,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step346554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346555⟩, True.intro⟩, step346556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249453 : Forces 13 101 12 [4,1,0,3,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step162917 : Forces 13 101 11 [4,1,0,3,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249450⟩, True.intro⟩, step249451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249452⟩, step249453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249454 : Forces 13 101 12 [4,1,0,3,0,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249455 : Forces 13 101 12 [4,1,11,3,0,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249456 : Forces 13 101 12 [4,1,0,3,11,0,9,7,10,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step346558 : Forces 13 101 13 [4,1,0,3,0,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346559 : Forces 13 101 13 [4,1,12,3,0,11,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346560 : Forces 13 101 13 [4,1,0,3,12,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346561 : Forces 13 101 13 [4,1,0,3,0,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step249457 : Forces 13 101 12 [4,1,0,3,0,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step346558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346559⟩, True.intro⟩, step346560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249458 : Forces 13 101 12 [4,1,0,3,0,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162918 : Forces 13 101 11 [4,1,0,3,0,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249455⟩, True.intro⟩, step249456⟩, step249457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162919 : Forces 13 101 11 [4,1,0,3,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step97162 : Forces 13 101 10 [4,1,0,3,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step162914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162915⟩, True.intro⟩, step162916⟩, step162917⟩, True.intro⟩, True.intro⟩, step162918⟩, step162919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97163 : Forces 13 101 10 [4,1,0,3,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e39482c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step162920 : Forces 13 101 11 [4,1,0,3,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162921 : Forces 13 101 11 [4,1,10,3,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162922 : Forces 13 101 11 [4,1,0,3,10,0,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step249459 : Forces 13 101 12 [4,1,0,3,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249460 : Forces 13 101 12 [4,1,11,3,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249461 : Forces 13 101 12 [4,1,0,3,11,10,0,7,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step346562 : Forces 13 101 13 [4,1,0,3,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346563 : Forces 13 101 13 [4,1,12,3,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346564 : Forces 13 101 13 [4,1,0,3,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346565 : Forces 13 101 13 [4,1,0,3,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step249462 : Forces 13 101 12 [4,1,0,3,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step346562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346563⟩, True.intro⟩, step346564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249463 : Forces 13 101 12 [4,1,0,3,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162923 : Forces 13 101 11 [4,1,0,3,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step249459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249460⟩, True.intro⟩, step249461⟩, True.intro⟩, step249462⟩, True.intro⟩, step249463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162924 : Forces 13 101 11 [4,1,0,3,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162925 : Forces 13 101 11 [4,1,0,3,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97164 : Forces 13 101 10 [4,1,0,3,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step162920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162921⟩, True.intro⟩, step162922⟩, step162923⟩, step162924⟩, True.intro⟩, step162925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47297 : Forces 13 101 9 [4,1,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step97158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97159⟩, True.intro⟩, step97160⟩, step97161⟩, step97162⟩, True.intro⟩, step97163⟩, step97164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20598 : Forces 13 101 8 [4,1,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47297
  decide +kernel

theorem step20599 : Forces 13 101 8 [4,1,0,3,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x64c524caa99e39482c518828c2),(1,p 0x64c524ca699e39482c518820c2),(2,p 0x64c524aa699e39482c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step97165 : Forces 13 101 10 [4,1,0,3,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step97166 : Forces 13 101 10 [4,1,9,3,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 4 9 11 13 ?_
  decide +kernel

theorem step97167 : Forces 13 101 10 [4,1,0,3,9,0,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1955344731439882c518828c2),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step162926 : Forces 13 101 11 [4,1,0,3,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162927 : Forces 13 101 11 [4,1,10,3,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162928 : Forces 13 101 11 [4,1,0,3,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step249464 : Forces 13 101 12 [4,1,0,3,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249465 : Forces 13 101 12 [4,1,11,3,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249466 : Forces 13 101 12 [4,1,0,3,11,9,10,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step346566 : Forces 13 101 13 [4,1,0,3,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346567 : Forces 13 101 13 [4,1,12,3,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346568 : Forces 13 101 13 [4,1,0,3,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346569 : Forces 13 101 13 [4,1,0,3,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step249467 : Forces 13 101 12 [4,1,0,3,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step346566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346567⟩, True.intro⟩, step346568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249468 : Forces 13 101 12 [4,1,0,3,0,9,10,0,11,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step162929 : Forces 13 101 11 [4,1,0,3,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step249464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249465⟩, True.intro⟩, step249466⟩, True.intro⟩, True.intro⟩, step249467⟩, step249468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249469 : Forces 13 101 12 [4,1,0,3,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249470 : Forces 13 101 12 [4,1,11,3,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249471 : Forces 13 101 12 [4,1,0,3,11,9,0,10,0,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a0890730739439c82c518820c2),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step346570 : Forces 13 101 13 [4,1,0,3,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346571 : Forces 13 101 13 [4,1,12,3,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346572 : Forces 13 101 13 [4,1,0,3,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346573 : Forces 13 101 13 [4,1,0,3,0,9,11,10,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step249472 : Forces 13 101 12 [4,1,0,3,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step346570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346571⟩, True.intro⟩, step346572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249473 : Forces 13 101 12 [4,1,0,3,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 10003 [(455,p 0x1524e62241482c518828c2),(227,p 0x1320e61e39482c518820c2),(227,p 0x1320e61e394824418820c2),(455,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step162930 : Forces 13 101 11 [4,1,0,3,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step249469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249470⟩, True.intro⟩, step249471⟩, True.intro⟩, step249472⟩, True.intro⟩, step249473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162931 : Forces 13 101 11 [4,1,0,3,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step97168 : Forces 13 101 10 [4,1,0,3,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step162926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162927⟩, True.intro⟩, step162928⟩, True.intro⟩, step162929⟩, step162930⟩, step162931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162932 : Forces 13 101 11 [4,1,0,3,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162933 : Forces 13 101 11 [4,1,10,3,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162934 : Forces 13 101 11 [4,1,0,3,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step249474 : Forces 13 101 12 [4,1,0,3,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249475 : Forces 13 101 12 [4,1,11,3,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249476 : Forces 13 101 12 [4,1,0,3,11,10,9,0,0,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x1954941c420c2c518820c2),(1,p 0x264210)] ?_
  decide +kernel

theorem step346574 : Forces 13 101 13 [4,1,0,3,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346575 : Forces 13 101 13 [4,1,12,3,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346576 : Forces 13 101 13 [4,1,0,3,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346577 : Forces 13 101 13 [4,1,0,3,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step249477 : Forces 13 101 12 [4,1,0,3,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step346574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346575⟩, True.intro⟩, step346576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249478 : Forces 13 101 12 [4,1,0,3,0,10,9,0,11,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step162935 : Forces 13 101 11 [4,1,0,3,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step249474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249475⟩, True.intro⟩, step249476⟩, True.intro⟩, True.intro⟩, step249477⟩, step249478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249479 : Forces 13 101 12 [4,1,0,3,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249480 : Forces 13 101 12 [4,1,11,3,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249481 : Forces 13 101 12 [4,1,0,3,11,0,9,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x64a4a04a4e44731439882c518828c2),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step346578 : Forces 13 101 13 [4,1,0,3,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346579 : Forces 13 101 13 [4,1,12,3,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346580 : Forces 13 101 13 [4,1,0,3,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346581 : Forces 13 101 13 [4,1,0,3,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step249482 : Forces 13 101 12 [4,1,0,3,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step346578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346579⟩, True.intro⟩, step346580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249483 : Forces 13 101 12 [4,1,0,3,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step162936 : Forces 13 101 11 [4,1,0,3,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step249479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249480⟩, True.intro⟩, step249481⟩, step249482⟩, True.intro⟩, True.intro⟩, step249483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162937 : Forces 13 101 11 [4,1,0,3,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97169 : Forces 13 101 10 [4,1,0,3,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step162932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162933⟩, True.intro⟩, step162934⟩, step162935⟩, True.intro⟩, step162936⟩, step162937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162938 : Forces 13 101 11 [4,1,0,3,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162939 : Forces 13 101 11 [4,1,10,3,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step162940 : Forces 13 101 11 [4,1,0,3,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step249484 : Forces 13 101 12 [4,1,0,3,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249485 : Forces 13 101 12 [4,1,11,3,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249486 : Forces 13 101 12 [4,1,0,3,11,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x64b4a0990730739439c82c518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step346582 : Forces 13 101 13 [4,1,0,3,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346583 : Forces 13 101 13 [4,1,12,3,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346584 : Forces 13 101 13 [4,1,0,3,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346585 : Forces 13 101 13 [4,1,0,3,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step249487 : Forces 13 101 12 [4,1,0,3,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step346582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346583⟩, True.intro⟩, step346584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249488 : Forces 13 101 12 [4,1,0,3,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162941 : Forces 13 101 11 [4,1,0,3,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step249484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249485⟩, True.intro⟩, step249486⟩, True.intro⟩, step249487⟩, True.intro⟩, step249488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249489 : Forces 13 101 12 [4,1,0,3,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249490 : Forces 13 101 12 [4,1,11,3,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step249491 : Forces 13 101 12 [4,1,0,3,11,0,10,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x64b4a04a4e44731439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step346586 : Forces 13 101 13 [4,1,0,3,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346587 : Forces 13 101 13 [4,1,12,3,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step346588 : Forces 13 101 13 [4,1,0,3,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346589 : Forces 13 101 13 [4,1,0,3,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step249492 : Forces 13 101 12 [4,1,0,3,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step346586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346587⟩, True.intro⟩, step346588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249493 : Forces 13 101 12 [4,1,0,3,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step162942 : Forces 13 101 11 [4,1,0,3,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step249489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249490⟩, True.intro⟩, step249491⟩, step249492⟩, True.intro⟩, True.intro⟩, step249493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162943 : Forces 13 101 11 [4,1,0,3,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step97170 : Forces 13 101 10 [4,1,0,3,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162939⟩, True.intro⟩, step162940⟩, step162941⟩, step162942⟩, True.intro⟩, step162943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97171 : Forces 13 101 10 [4,1,0,3,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 11 [(1,p 0xaa679a314824418820c2),(1,p 0x9a279a314824418818c2),(3,p 0x2279a294a)] ?_
  decide +kernel

theorem step47298 : Forces 13 101 9 [4,1,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step97165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97166⟩, True.intro⟩, step97167⟩, step97168⟩, step97169⟩, step97170⟩, step97171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20600 : Forces 13 101 8 [4,1,0,3,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step47298
  decide +kernel

theorem step1064 : Forces 13 101 5 [0,1,4,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a2394814a30a510b),(1,p 0xcb2ca69a278c5209),(1,p 0xcb29a689e68a5207),(6,p 0x3)] ?_
  decide +kernel

theorem step1065 : Forces 13 101 5 [0,1,0,3,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(455,p 0x32cb2caa990628831058a310b),(227,p 0x32cb2aa688e628731058a3109),(227,p 0x32cb2aa688e62873104883109),(455,p 0x32cae9a288c62863104883109),(1363,p 0x16b585),(1364,p 0x3)] ?_
  decide +kernel

theorem step1066 : Forces 13 101 5 [0,1,0,3,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(435,p 0x32cb2caa49cc44829068c310b),(869,p 0x32cb29a641cc3c62904883109),(435,p 0x19294a108405)] ?_
  decide +kernel

theorem step1067 : Forces 13 101 5 [0,1,0,3,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(345,p 0x32cb2c96839344829058a310b),(345,p 0x32cb2a9283913c729058a3109),(689,p 0x32cae99283913c62904883109),(345,p 0xc94a505),(690,p 0x16b585)] ?_
  decide +kernel

theorem step1068 : Forces 13 101 5 [0,1,0,3,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x32cb2625055344829058a310b),(227,p 0x32cb252504d13c729058a3109),(227,p 0x32cb252504d13c72904883109),(455,p 0x32cae4a504513462904883109),(1363,p 0x16b585),(1364,p 0x3)] ?_
  decide +kernel

theorem step1069 : Forces 13 101 5 [0,1,0,3,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a4994d344729058a310b),(666,p 0x32c98a4934d13c62904883109),(4000,p 0x3)] ?_
  decide +kernel

theorem step1070 : Forces 13 101 5 [0,1,0,3,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10003 [(51,p 0x3262d46595d344829068c310b),(434,p 0x3262d465955144829058a310b),(51,p 0x3262d46594d13c72905883109),(127,p 0x3262d46554d13c72905883109),(51,p 0x3262d46554d13c62904883109),(230,p 0x3262d46534d13c62904883109),(178,p 0x3262d46534513c62904883109),(51,p 0x3262d46534513462904883109),(205,p 0x3262d45d34513462904883109),(204,p 0x19316a2278c6305),(306,p 0x3)] ?_
  decide +kernel

theorem step3452 : Forces 13 101 6 [0,1,0,3,0,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d344729058a310b),(1,p 0x196534d13c62904883109),(1,p 0x194d344f3452903863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3453 : Forces 13 101 6 [5,1,0,3,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3454 : Forces 13 101 6 [0,1,5,3,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3455 : Forces 13 101 6 [0,1,0,3,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae990628831068a310b),(117,p 0xcb2ba688e628731058a3109),(118,p 0xcb29a688e62873105883109),(118,p 0xcb29a688e62863104883109),(117,p 0xcb29a288e62863104883109),(353,p 0xcae9a288c62863104883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3456 : Forces 13 101 6 [0,1,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3457 : Forces 13 101 6 [0,1,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2c96839344829068a310b),(117,p 0xcb2b9283913c729058a3109),(118,p 0xcb299283913c72905883109),(118,p 0xcb299283913c62904883109),(117,p 0xcb299083913c62904883109),(353,p 0xcae99083913462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3458 : Forces 13 101 6 [0,1,0,3,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb262505d344829068a310b),(117,p 0xcb25a504d13c729058a3109),(118,p 0xcb24a504d13c72905883109),(118,p 0xcb24a504d13c62904883109),(117,p 0xcb24a504513c62904883109),(353,p 0xcae4a504513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3459 : Forces 13 101 6 [0,1,0,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xc98a4995d344829068a310b),(117,p 0xc98a4974d13c729058a3109),(118,p 0xc98a4934d13c72905883109),(118,p 0xc98a4934d13c62904883109),(117,p 0xc98a4934513c62904883109),(353,p 0xc96a4934513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3460 : Forces 13 101 6 [0,1,0,3,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(471,p 0x6595d344829068a310b),(117,p 0x6574d13c729058a3109),(118,p 0x6534d13c72905883109),(118,p 0x6534d13c62904883109),(117,p 0x6534513c62904883109),(353,p 0x5d34513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step1071 : Forces 13 101 5 [0,1,0,3,0,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3453⟩, True.intro⟩, step3454⟩, True.intro⟩, step3455⟩, step3456⟩, step3457⟩, step3458⟩, step3459⟩, step3460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1072 : Forces 13 101 5 [0,1,0,0,3,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d320c51e58a310b),(1,p 0x6596534d11cc51a4883109),(1,p 0x6594d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9229 : Forces 13 101 7 [4,1,0,0,3,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9230 : Forces 13 101 7 [4,1,6,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1965955344831458a41852082902),(1,p 0x32aa689e318c)] ?_
  decide +kernel

theorem step9231 : Forces 13 101 7 [4,1,0,6,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0x196596554c8314418834618828c2),(357,p 0x1965965344831439882c518828c2),(178,p 0x1965955344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step9232 : Forces 13 101 7 [4,1,0,0,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x1965965524e612728f34618830c2),(666,p 0x196554d11ce60e728b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

end Pure13L101
