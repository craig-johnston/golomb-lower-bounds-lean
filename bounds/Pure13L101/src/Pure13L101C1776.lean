import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44374 : Forces 13 101 9 [2,1,0,5,0,0,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44375 : Forces 13 101 9 [2,1,8,5,0,0,0,7,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step44376 : Forces 13 101 9 [2,1,0,5,8,0,0,7,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91475 : Forces 13 101 10 [2,1,0,5,0,8,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91476 : Forces 13 101 10 [2,1,9,5,0,8,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91477 : Forces 13 101 10 [2,1,0,5,9,8,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step236867 : Forces 13 101 12 [2,1,0,5,0,8,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236868 : Forces 13 101 12 [2,1,11,5,0,8,9,7,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step236869 : Forces 13 101 12 [2,1,0,5,11,8,9,7,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332393 : Forces 13 101 13 [2,1,0,5,0,8,9,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332394 : Forces 13 101 13 [2,1,12,5,0,8,9,7,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step332395 : Forces 13 101 13 [2,1,0,5,12,8,9,7,11,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step332396 : Forces 13 101 13 [2,1,0,5,0,8,9,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step236870 : Forces 13 101 12 [2,1,0,5,0,8,9,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step332393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332394⟩, True.intro⟩, step332395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236871 : Forces 13 101 12 [2,1,0,5,0,8,9,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154989 : Forces 13 101 11 [2,1,0,5,0,8,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step236867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236868⟩, True.intro⟩, step236869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236870⟩, step236871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91478 : Forces 13 101 10 [2,1,0,5,0,8,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154989
  decide +kernel

theorem step236872 : Forces 13 101 12 [2,1,0,5,0,8,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236873 : Forces 13 101 12 [2,1,11,5,0,8,0,7,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step236874 : Forces 13 101 12 [2,1,0,5,11,8,0,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step332397 : Forces 13 101 13 [2,1,0,5,0,8,11,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332398 : Forces 13 101 13 [2,1,12,5,0,8,11,7,9,0,6,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step332399 : Forces 13 101 13 [2,1,0,5,12,8,11,7,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332400 : Forces 13 101 13 [2,1,0,5,0,8,11,7,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step236875 : Forces 13 101 12 [2,1,0,5,0,8,11,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step332397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332398⟩, True.intro⟩, step332399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236876 : Forces 13 101 12 [2,1,0,5,0,8,0,7,9,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154990 : Forces 13 101 11 [2,1,0,5,0,8,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step236872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236873⟩, True.intro⟩, step236874⟩, True.intro⟩, step236875⟩, True.intro⟩, True.intro⟩, step236876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91479 : Forces 13 101 10 [2,1,0,5,0,8,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154990
  decide +kernel

theorem step236877 : Forces 13 101 12 [2,1,0,5,0,8,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236878 : Forces 13 101 12 [2,1,11,5,0,8,0,7,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step236879 : Forces 13 101 12 [2,1,0,5,11,8,0,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236880 : Forces 13 101 12 [2,1,0,5,0,8,11,7,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step236881 : Forces 13 101 12 [2,1,0,5,0,8,0,7,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154991 : Forces 13 101 11 [2,1,0,5,0,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step236877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236878⟩, True.intro⟩, step236879⟩, True.intro⟩, step236880⟩, True.intro⟩, step236881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91480 : Forces 13 101 10 [2,1,0,5,0,8,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step154991
  decide +kernel

theorem step44377 : Forces 13 101 9 [2,1,0,5,0,8,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step91475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91476⟩, True.intro⟩, step91477⟩, True.intro⟩, step91478⟩, True.intro⟩, step91479⟩, step91480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91481 : Forces 13 101 10 [2,1,0,5,0,0,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91482 : Forces 13 101 10 [2,1,9,5,0,0,8,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91483 : Forces 13 101 10 [2,1,0,5,9,0,8,7,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step236882 : Forces 13 101 12 [2,1,0,5,0,9,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236883 : Forces 13 101 12 [2,1,11,5,0,9,8,7,0,0,6,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step236884 : Forces 13 101 12 [2,1,0,5,11,9,8,7,0,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step332401 : Forces 13 101 13 [2,1,0,5,0,9,8,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332402 : Forces 13 101 13 [2,1,12,5,0,9,8,7,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step332403 : Forces 13 101 13 [2,1,0,5,12,9,8,7,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332404 : Forces 13 101 13 [2,1,0,5,0,9,8,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step236885 : Forces 13 101 12 [2,1,0,5,0,9,8,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step332401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332402⟩, True.intro⟩, step332403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236886 : Forces 13 101 12 [2,1,0,5,0,9,8,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154992 : Forces 13 101 11 [2,1,0,5,0,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step236882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236883⟩, True.intro⟩, step236884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236885⟩, step236886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91484 : Forces 13 101 10 [2,1,0,5,0,9,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154992
  decide +kernel

theorem step91485 : Forces 13 101 10 [2,1,0,5,0,0,8,7,9,0,6,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step91486 : Forces 13 101 10 [2,1,0,5,0,0,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44378 : Forces 13 101 9 [2,1,0,5,0,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step91481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91482⟩, True.intro⟩, step91483⟩, step91484⟩, True.intro⟩, True.intro⟩, step91485⟩, step91486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91487 : Forces 13 101 10 [2,1,0,5,0,0,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step91488 : Forces 13 101 10 [2,1,9,5,0,0,0,7,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91489 : Forces 13 101 10 [2,1,0,5,9,0,0,7,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step236887 : Forces 13 101 12 [2,1,0,5,0,9,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236888 : Forces 13 101 12 [2,1,11,5,0,9,0,7,8,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236889 : Forces 13 101 12 [2,1,0,5,11,9,0,7,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332405 : Forces 13 101 13 [2,1,0,5,0,9,11,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332406 : Forces 13 101 13 [2,1,12,5,0,9,11,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332407 : Forces 13 101 13 [2,1,0,5,12,9,11,7,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332408 : Forces 13 101 13 [2,1,0,5,0,9,11,7,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step236890 : Forces 13 101 12 [2,1,0,5,0,9,11,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step332405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332406⟩, True.intro⟩, step332407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236891 : Forces 13 101 12 [2,1,0,5,0,9,0,7,8,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154993 : Forces 13 101 11 [2,1,0,5,0,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step236887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236888⟩, True.intro⟩, step236889⟩, True.intro⟩, step236890⟩, True.intro⟩, True.intro⟩, step236891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91490 : Forces 13 101 10 [2,1,0,5,0,9,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154993
  decide +kernel

theorem step91491 : Forces 13 101 10 [2,1,0,5,0,0,9,7,8,0,6,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step91492 : Forces 13 101 10 [2,1,0,5,0,0,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44379 : Forces 13 101 9 [2,1,0,5,0,0,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step91487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91488⟩, True.intro⟩, step91489⟩, step91490⟩, step91491⟩, True.intro⟩, True.intro⟩, step91492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91493 : Forces 13 101 10 [2,1,0,5,0,0,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91494 : Forces 13 101 10 [2,1,9,5,0,0,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91495 : Forces 13 101 10 [2,1,0,5,9,0,0,7,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step236892 : Forces 13 101 12 [2,1,0,5,0,9,0,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236893 : Forces 13 101 12 [2,1,11,5,0,9,0,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step332409 : Forces 13 101 13 [2,1,0,5,11,9,0,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332410 : Forces 13 101 13 [2,1,12,5,11,9,0,7,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step395703 : Forces 13 101 14 [2,1,0,5,11,9,12,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395704 : Forces 13 101 14 [2,1,13,5,11,9,12,7,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step395705 : Forces 13 101 14 [2,1,0,5,11,9,12,7,13,8,6,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step332411 : Forces 13 101 13 [2,1,0,5,11,9,12,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332412 : Forces 13 101 13 [2,1,0,5,11,9,0,7,12,8,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step236894 : Forces 13 101 12 [2,1,0,5,11,9,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step332409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332411⟩, True.intro⟩, step332412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236895 : Forces 13 101 12 [2,1,0,5,0,9,11,7,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step236896 : Forces 13 101 12 [2,1,0,5,0,9,0,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step154994 : Forces 13 101 11 [2,1,0,5,0,9,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step236892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236893⟩, True.intro⟩, step236894⟩, True.intro⟩, step236895⟩, True.intro⟩, step236896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91496 : Forces 13 101 10 [2,1,0,5,0,9,0,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154994
  decide +kernel

theorem step236897 : Forces 13 101 12 [2,1,0,5,0,0,9,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236898 : Forces 13 101 12 [2,1,11,5,0,0,9,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236899 : Forces 13 101 12 [2,1,0,5,11,0,9,7,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332413 : Forces 13 101 13 [2,1,0,5,0,11,9,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332414 : Forces 13 101 13 [2,1,12,5,0,11,9,7,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step395706 : Forces 13 101 14 [2,1,0,5,12,11,9,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395707 : Forces 13 101 14 [2,1,13,5,12,11,9,7,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step395708 : Forces 13 101 14 [2,1,0,5,12,11,9,7,13,8,6,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step332415 : Forces 13 101 13 [2,1,0,5,12,11,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332416 : Forces 13 101 13 [2,1,0,5,0,11,9,7,12,8,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step236900 : Forces 13 101 12 [2,1,0,5,0,11,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step332413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332414⟩, True.intro⟩, step332415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236901 : Forces 13 101 12 [2,1,0,5,0,0,9,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step154995 : Forces 13 101 11 [2,1,0,5,0,0,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step236897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236898⟩, True.intro⟩, step236899⟩, step236900⟩, True.intro⟩, True.intro⟩, step236901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91497 : Forces 13 101 10 [2,1,0,5,0,0,9,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154995
  decide +kernel

theorem step91498 : Forces 13 101 10 [2,1,0,5,0,0,0,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step44380 : Forces 13 101 9 [2,1,0,5,0,0,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step91493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91494⟩, True.intro⟩, step91495⟩, step91496⟩, step91497⟩, True.intro⟩, step91498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19741 : Forces 13 101 8 [2,1,0,5,0,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step44374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44375⟩, True.intro⟩, step44376⟩, step44377⟩, step44378⟩, True.intro⟩, step44379⟩, step44380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44381 : Forces 13 101 9 [2,1,0,5,0,0,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step44382 : Forces 13 101 9 [2,1,8,5,0,0,0,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step44383 : Forces 13 101 9 [2,1,0,5,8,0,0,0,7,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91499 : Forces 13 101 10 [2,1,0,5,0,8,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91500 : Forces 13 101 10 [2,1,9,5,0,8,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step236902 : Forces 13 101 12 [2,1,0,5,9,8,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236903 : Forces 13 101 12 [2,1,11,5,9,8,0,0,7,0,6,4] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step332417 : Forces 13 101 13 [2,1,0,5,9,8,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332418 : Forces 13 101 13 [2,1,12,5,9,8,11,0,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step332419 : Forces 13 101 13 [2,1,0,5,9,8,11,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step332420 : Forces 13 101 13 [2,1,0,5,9,8,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step236904 : Forces 13 101 12 [2,1,0,5,9,8,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332419⟩, True.intro⟩, step332420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236905 : Forces 13 101 12 [2,1,0,5,9,8,0,11,7,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step236906 : Forces 13 101 12 [2,1,0,5,9,8,0,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step154996 : Forces 13 101 11 [2,1,0,5,9,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step236902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236904⟩, step236905⟩, True.intro⟩, step236906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91501 : Forces 13 101 10 [2,1,0,5,9,8,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154996
  decide +kernel

theorem step236907 : Forces 13 101 12 [2,1,0,5,0,8,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236908 : Forces 13 101 12 [2,1,11,5,0,8,9,0,7,0,6,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step332421 : Forces 13 101 13 [2,1,0,5,11,8,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332422 : Forces 13 101 13 [2,1,12,5,11,8,9,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step332423 : Forces 13 101 13 [2,1,0,5,11,8,9,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step332424 : Forces 13 101 13 [2,1,0,5,11,8,9,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step236909 : Forces 13 101 12 [2,1,0,5,11,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332423⟩, True.intro⟩, step332424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332425 : Forces 13 101 13 [2,1,0,5,0,8,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332426 : Forces 13 101 13 [2,1,12,5,0,8,9,11,7,0,6,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step332427 : Forces 13 101 13 [2,1,0,5,12,8,9,11,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step332428 : Forces 13 101 13 [2,1,0,5,0,8,9,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step236910 : Forces 13 101 12 [2,1,0,5,0,8,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332426⟩, True.intro⟩, step332427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236911 : Forces 13 101 12 [2,1,0,5,0,8,9,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154997 : Forces 13 101 11 [2,1,0,5,0,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step236907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236908⟩, True.intro⟩, step236909⟩, True.intro⟩, True.intro⟩, step236910⟩, True.intro⟩, step236911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91502 : Forces 13 101 10 [2,1,0,5,0,8,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154997
  decide +kernel

theorem step236912 : Forces 13 101 12 [2,1,0,5,0,8,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236913 : Forces 13 101 12 [2,1,11,5,0,8,0,9,7,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step236914 : Forces 13 101 12 [2,1,0,5,11,8,0,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step332429 : Forces 13 101 13 [2,1,0,5,0,8,11,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332430 : Forces 13 101 13 [2,1,12,5,0,8,11,9,7,0,6,4] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step332431 : Forces 13 101 13 [2,1,0,5,12,8,11,9,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step332432 : Forces 13 101 13 [2,1,0,5,0,8,11,9,7,12,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step236915 : Forces 13 101 12 [2,1,0,5,0,8,11,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step332429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332430⟩, True.intro⟩, step332431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236916 : Forces 13 101 12 [2,1,0,5,0,8,0,9,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154998 : Forces 13 101 11 [2,1,0,5,0,8,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step236912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236913⟩, True.intro⟩, step236914⟩, True.intro⟩, step236915⟩, True.intro⟩, True.intro⟩, step236916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91503 : Forces 13 101 10 [2,1,0,5,0,8,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154998
  decide +kernel

theorem step91504 : Forces 13 101 10 [2,1,0,5,0,8,0,0,7,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44384 : Forces 13 101 9 [2,1,0,5,0,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step91499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91500⟩, True.intro⟩, step91501⟩, True.intro⟩, step91502⟩, step91503⟩, True.intro⟩, step91504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91505 : Forces 13 101 10 [2,1,0,5,0,0,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91506 : Forces 13 101 10 [2,1,9,5,0,0,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91507 : Forces 13 101 10 [2,1,0,5,9,0,8,0,7,0,6,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step236917 : Forces 13 101 12 [2,1,0,5,0,9,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236918 : Forces 13 101 12 [2,1,11,5,0,9,8,0,7,0,6,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step332433 : Forces 13 101 13 [2,1,0,5,11,9,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332434 : Forces 13 101 13 [2,1,12,5,11,9,8,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step332435 : Forces 13 101 13 [2,1,0,5,11,9,8,12,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step332436 : Forces 13 101 13 [2,1,0,5,11,9,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step236919 : Forces 13 101 12 [2,1,0,5,11,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332435⟩, True.intro⟩, step332436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332437 : Forces 13 101 13 [2,1,0,5,0,9,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332438 : Forces 13 101 13 [2,1,12,5,0,9,8,11,7,0,6,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step332439 : Forces 13 101 13 [2,1,0,5,12,9,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332440 : Forces 13 101 13 [2,1,0,5,0,9,8,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step236920 : Forces 13 101 12 [2,1,0,5,0,9,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332438⟩, True.intro⟩, step332439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236921 : Forces 13 101 12 [2,1,0,5,0,9,8,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step154999 : Forces 13 101 11 [2,1,0,5,0,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step236917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236918⟩, True.intro⟩, step236919⟩, True.intro⟩, True.intro⟩, step236920⟩, True.intro⟩, step236921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91508 : Forces 13 101 10 [2,1,0,5,0,9,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154999
  decide +kernel

theorem step91509 : Forces 13 101 10 [2,1,0,5,0,0,8,9,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step91510 : Forces 13 101 10 [2,1,0,5,0,0,8,0,7,9,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44385 : Forces 13 101 9 [2,1,0,5,0,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step91505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91506⟩, True.intro⟩, step91507⟩, step91508⟩, True.intro⟩, step91509⟩, True.intro⟩, step91510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91511 : Forces 13 101 10 [2,1,0,5,0,0,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step91512 : Forces 13 101 10 [2,1,9,5,0,0,0,8,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91513 : Forces 13 101 10 [2,1,0,5,9,0,0,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step236922 : Forces 13 101 12 [2,1,0,5,0,9,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236923 : Forces 13 101 12 [2,1,11,5,0,9,0,8,7,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236924 : Forces 13 101 12 [2,1,0,5,11,9,0,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332441 : Forces 13 101 13 [2,1,0,5,0,9,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332442 : Forces 13 101 13 [2,1,12,5,0,9,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332443 : Forces 13 101 13 [2,1,0,5,12,9,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332444 : Forces 13 101 13 [2,1,0,5,0,9,11,8,7,12,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step236925 : Forces 13 101 12 [2,1,0,5,0,9,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step332441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332442⟩, True.intro⟩, step332443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236926 : Forces 13 101 12 [2,1,0,5,0,9,0,8,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155000 : Forces 13 101 11 [2,1,0,5,0,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step236922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236923⟩, True.intro⟩, step236924⟩, True.intro⟩, step236925⟩, True.intro⟩, True.intro⟩, step236926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91514 : Forces 13 101 10 [2,1,0,5,0,9,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155000
  decide +kernel

theorem step91515 : Forces 13 101 10 [2,1,0,5,0,0,9,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step91516 : Forces 13 101 10 [2,1,0,5,0,0,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44386 : Forces 13 101 9 [2,1,0,5,0,0,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step91511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91512⟩, True.intro⟩, step91513⟩, step91514⟩, step91515⟩, True.intro⟩, True.intro⟩, step91516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44387 : Forces 13 101 9 [2,1,0,5,0,0,0,0,7,8,6,4] [] Required := by
  refine priced 9999 [(690,p 0xcaa99e39482c518828c2),(344,p 0xaa689e394824418820c2),(345,p 0x9a279e314824418818c2)] ?_
  decide +kernel

theorem step19742 : Forces 13 101 8 [2,1,0,5,0,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step44381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44382⟩, True.intro⟩, step44383⟩, step44384⟩, step44385⟩, step44386⟩, True.intro⟩, step44387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44388 : Forces 13 101 9 [2,1,0,5,0,0,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step44389 : Forces 13 101 9 [2,1,8,5,0,0,0,0,0,7,6,4] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step44390 : Forces 13 101 9 [2,1,0,5,8,0,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step91517 : Forces 13 101 10 [2,1,0,5,0,8,0,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91518 : Forces 13 101 10 [2,1,9,5,0,8,0,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91519 : Forces 13 101 10 [2,1,0,5,9,8,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step91520 : Forces 13 101 10 [2,1,0,5,0,8,9,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step236927 : Forces 13 101 12 [2,1,0,5,0,8,0,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236928 : Forces 13 101 12 [2,1,11,5,0,8,0,9,0,7,6,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step332445 : Forces 13 101 13 [2,1,0,5,11,8,0,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332446 : Forces 13 101 13 [2,1,12,5,11,8,0,9,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step428974 : Forces 13 101 15 [2,1,0,5,11,8,12,9,0,7,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428975 : Forces 13 101 15 [2,1,14,5,11,8,12,9,0,7,6,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428976 : Forces 13 101 15 [2,1,0,5,11,8,12,9,14,7,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step395709 : Forces 13 101 14 [2,1,0,5,11,8,12,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step428974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332447 : Forces 13 101 13 [2,1,0,5,11,8,12,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395709
  decide +kernel

theorem step332448 : Forces 13 101 13 [2,1,0,5,11,8,0,9,12,7,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step236929 : Forces 13 101 12 [2,1,0,5,11,8,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step332445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332447⟩, True.intro⟩, step332448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332449 : Forces 13 101 13 [2,1,0,5,0,8,11,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332450 : Forces 13 101 13 [2,1,12,5,0,8,11,9,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step332451 : Forces 13 101 13 [2,1,0,5,12,8,11,9,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332452 : Forces 13 101 13 [2,1,0,5,0,8,11,9,12,7,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step236930 : Forces 13 101 12 [2,1,0,5,0,8,11,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step332449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332450⟩, True.intro⟩, step332451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236931 : Forces 13 101 12 [2,1,0,5,0,8,0,9,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155001 : Forces 13 101 11 [2,1,0,5,0,8,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step236927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236928⟩, True.intro⟩, step236929⟩, True.intro⟩, step236930⟩, True.intro⟩, step236931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91521 : Forces 13 101 10 [2,1,0,5,0,8,0,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155001
  decide +kernel

theorem step91522 : Forces 13 101 10 [2,1,0,5,0,8,0,0,9,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44391 : Forces 13 101 9 [2,1,0,5,0,8,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step91517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91518⟩, True.intro⟩, step91519⟩, True.intro⟩, step91520⟩, step91521⟩, step91522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91523 : Forces 13 101 10 [2,1,0,5,0,0,8,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91524 : Forces 13 101 10 [2,1,9,5,0,0,8,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step236932 : Forces 13 101 12 [2,1,0,5,9,0,8,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236933 : Forces 13 101 12 [2,1,11,5,9,0,8,0,0,7,6,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step236934 : Forces 13 101 12 [2,1,0,5,9,11,8,0,0,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step332453 : Forces 13 101 13 [2,1,0,5,9,0,8,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332454 : Forces 13 101 13 [2,1,12,5,9,0,8,11,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step443185 : Forces 13 101 16 [2,1,0,5,9,12,8,11,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443186 : Forces 13 101 16 [2,1,15,5,9,12,8,11,0,7,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step443187 : Forces 13 101 16 [2,1,0,5,9,12,8,11,15,7,6,4] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step428977 : Forces 13 101 15 [2,1,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step443185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395710 : Forces 13 101 14 [2,1,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step428977
  decide +kernel

theorem step332455 : Forces 13 101 13 [2,1,0,5,9,12,8,11,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395710
  decide +kernel

theorem step332456 : Forces 13 101 13 [2,1,0,5,9,0,8,11,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step236935 : Forces 13 101 12 [2,1,0,5,9,0,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step332453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332454⟩, True.intro⟩, True.intro⟩, step332455⟩, True.intro⟩, True.intro⟩, step332456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236936 : Forces 13 101 12 [2,1,0,5,9,0,8,0,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step155002 : Forces 13 101 11 [2,1,0,5,9,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step236932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236933⟩, True.intro⟩, True.intro⟩, step236934⟩, True.intro⟩, step236935⟩, step236936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91525 : Forces 13 101 10 [2,1,0,5,9,0,8,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155002
  decide +kernel

theorem step91526 : Forces 13 101 10 [2,1,0,5,0,9,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step91527 : Forces 13 101 10 [2,1,0,5,0,0,8,9,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91528 : Forces 13 101 10 [2,1,0,5,0,0,8,0,9,7,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44392 : Forces 13 101 9 [2,1,0,5,0,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step91523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91524⟩, True.intro⟩, step91525⟩, step91526⟩, True.intro⟩, step91527⟩, step91528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91529 : Forces 13 101 10 [2,1,0,5,0,0,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step91530 : Forces 13 101 10 [2,1,9,5,0,0,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91531 : Forces 13 101 10 [2,1,0,5,9,0,0,8,0,7,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step236937 : Forces 13 101 12 [2,1,0,5,0,9,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236938 : Forces 13 101 12 [2,1,11,5,0,9,0,8,0,7,6,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step332457 : Forces 13 101 13 [2,1,0,5,11,9,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332458 : Forces 13 101 13 [2,1,12,5,11,9,0,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step332459 : Forces 13 101 13 [2,1,0,5,11,9,12,8,0,7,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step332460 : Forces 13 101 13 [2,1,0,5,11,9,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step236939 : Forces 13 101 12 [2,1,0,5,11,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332459⟩, True.intro⟩, step332460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332461 : Forces 13 101 13 [2,1,0,5,0,9,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332462 : Forces 13 101 13 [2,1,12,5,0,9,11,8,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step332463 : Forces 13 101 13 [2,1,0,5,12,9,11,8,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332464 : Forces 13 101 13 [2,1,0,5,0,9,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step236940 : Forces 13 101 12 [2,1,0,5,0,9,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332462⟩, True.intro⟩, step332463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236941 : Forces 13 101 12 [2,1,0,5,0,9,0,8,11,7,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155003 : Forces 13 101 11 [2,1,0,5,0,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step236937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236938⟩, True.intro⟩, step236939⟩, True.intro⟩, step236940⟩, True.intro⟩, step236941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91532 : Forces 13 101 10 [2,1,0,5,0,9,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155003
  decide +kernel

theorem step91533 : Forces 13 101 10 [2,1,0,5,0,0,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91534 : Forces 13 101 10 [2,1,0,5,0,0,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44393 : Forces 13 101 9 [2,1,0,5,0,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step91529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91530⟩, True.intro⟩, step91531⟩, step91532⟩, step91533⟩, True.intro⟩, step91534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44394 : Forces 13 101 9 [2,1,0,5,0,0,0,0,8,7,6,4] [] Required := by
  refine priced 9999 [(690,p 0xcaa99e39482c518828c2),(344,p 0xaa689e394824418820c2),(345,p 0x9a279e314824418818c2)] ?_
  decide +kernel

theorem step19743 : Forces 13 101 8 [2,1,0,5,0,0,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step44388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44389⟩, True.intro⟩, step44390⟩, step44391⟩, step44392⟩, step44393⟩, step44394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8984 : Forces 13 101 7 [2,1,0,0,5,0,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step8985 : Forces 13 101 7 [2,1,6,0,5,0,0,0,0,0,0,4] [] Required := by
  refine priced 8 [(1,p 0x1965955344831458a41852082902),(1,p 0x32aa689e318c)] ?_
  decide +kernel

theorem step8986 : Forces 13 101 7 [2,1,0,6,5,0,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0x196596534c831439882c518828c2),(741,p 0x196595d344831439882c518828c2),(370,p 0xcae9a279a318a)] ?_
  decide +kernel

end Pure13L101
