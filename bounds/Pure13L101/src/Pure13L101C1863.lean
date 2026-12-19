import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93858 : Forces 13 101 10 [3,1,0,6,0,0,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93859 : Forces 13 101 10 [3,1,9,6,0,0,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step93860 : Forces 13 101 10 [3,1,0,6,9,0,0,8,0,0,2,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(278,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step157629 : Forces 13 101 11 [3,1,0,6,0,9,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157630 : Forces 13 101 11 [3,1,10,6,0,9,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step240355 : Forces 13 101 12 [3,1,0,6,10,9,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240356 : Forces 13 101 12 [3,1,11,6,10,9,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step240357 : Forces 13 101 12 [3,1,0,6,10,9,11,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step240358 : Forces 13 101 12 [3,1,0,6,10,9,0,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step240359 : Forces 13 101 12 [3,1,0,6,10,9,0,8,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step157631 : Forces 13 101 11 [3,1,0,6,10,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240357⟩, True.intro⟩, step240358⟩, step240359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240360 : Forces 13 101 12 [3,1,0,6,0,9,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240361 : Forces 13 101 12 [3,1,11,6,0,9,10,8,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step335840 : Forces 13 101 13 [3,1,0,6,11,9,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335841 : Forces 13 101 13 [3,1,12,6,11,9,10,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step335842 : Forces 13 101 13 [3,1,0,6,11,9,10,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step335843 : Forces 13 101 13 [3,1,0,6,11,9,10,8,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240362 : Forces 13 101 12 [3,1,0,6,11,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step335840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335842⟩, step335843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240363 : Forces 13 101 12 [3,1,0,6,0,9,10,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240364 : Forces 13 101 12 [3,1,0,6,0,9,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157632 : Forces 13 101 11 [3,1,0,6,0,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240361⟩, True.intro⟩, step240362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240363⟩, step240364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240365 : Forces 13 101 12 [3,1,0,6,0,9,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240366 : Forces 13 101 12 [3,1,11,6,0,9,0,8,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step240367 : Forces 13 101 12 [3,1,0,6,11,9,0,8,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335844 : Forces 13 101 13 [3,1,0,6,0,9,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335845 : Forces 13 101 13 [3,1,12,6,0,9,11,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step335846 : Forces 13 101 13 [3,1,0,6,12,9,11,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step335847 : Forces 13 101 13 [3,1,0,6,0,9,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240368 : Forces 13 101 12 [3,1,0,6,0,9,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step335844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335845⟩, True.intro⟩, step335846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240369 : Forces 13 101 12 [3,1,0,6,0,9,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157633 : Forces 13 101 11 [3,1,0,6,0,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240366⟩, True.intro⟩, step240367⟩, True.intro⟩, step240368⟩, True.intro⟩, True.intro⟩, step240369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240370 : Forces 13 101 12 [3,1,0,6,0,9,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240371 : Forces 13 101 12 [3,1,11,6,0,9,0,8,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step240372 : Forces 13 101 12 [3,1,0,6,11,9,0,8,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step397212 : Forces 13 101 14 [3,1,0,6,0,9,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397213 : Forces 13 101 14 [3,1,13,6,0,9,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397214 : Forces 13 101 14 [3,1,0,6,13,9,11,8,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step397215 : Forces 13 101 14 [3,1,0,6,0,9,11,8,13,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step335848 : Forces 13 101 13 [3,1,0,6,0,9,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step397212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397213⟩, True.intro⟩, step397214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240373 : Forces 13 101 12 [3,1,0,6,0,9,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step335848
  decide +kernel

theorem step240374 : Forces 13 101 12 [3,1,0,6,0,9,0,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157634 : Forces 13 101 11 [3,1,0,6,0,9,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step240370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240371⟩, True.intro⟩, step240372⟩, True.intro⟩, step240373⟩, True.intro⟩, step240374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93861 : Forces 13 101 10 [3,1,0,6,0,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157630⟩, True.intro⟩, step157631⟩, True.intro⟩, step157632⟩, True.intro⟩, step157633⟩, step157634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157635 : Forces 13 101 11 [3,1,0,6,0,0,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157636 : Forces 13 101 11 [3,1,10,6,0,0,9,8,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step240375 : Forces 13 101 12 [3,1,0,6,10,0,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240376 : Forces 13 101 12 [3,1,11,6,10,0,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step335849 : Forces 13 101 13 [3,1,0,6,10,11,9,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335850 : Forces 13 101 13 [3,1,12,6,10,11,9,8,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step335851 : Forces 13 101 13 [3,1,0,6,10,11,9,8,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step397216 : Forces 13 101 14 [3,1,0,6,10,11,9,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397217 : Forces 13 101 14 [3,1,13,6,10,11,9,8,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step397218 : Forces 13 101 14 [3,1,0,6,10,11,9,8,13,12,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step335852 : Forces 13 101 13 [3,1,0,6,10,11,9,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step397216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240377 : Forces 13 101 12 [3,1,0,6,10,11,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step335849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335851⟩, step335852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240378 : Forces 13 101 12 [3,1,0,6,10,0,9,8,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step240379 : Forces 13 101 12 [3,1,0,6,10,0,9,8,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step157637 : Forces 13 101 11 [3,1,0,6,10,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240376⟩, True.intro⟩, True.intro⟩, step240377⟩, True.intro⟩, True.intro⟩, step240378⟩, step240379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240380 : Forces 13 101 12 [3,1,0,6,0,10,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240381 : Forces 13 101 12 [3,1,11,6,0,10,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step240382 : Forces 13 101 12 [3,1,0,6,11,10,9,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step240383 : Forces 13 101 12 [3,1,0,6,0,10,9,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step335853 : Forces 13 101 13 [3,1,0,6,0,10,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335854 : Forces 13 101 13 [3,1,12,6,0,10,9,8,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step335855 : Forces 13 101 13 [3,1,0,6,12,10,9,8,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step335856 : Forces 13 101 13 [3,1,0,6,0,10,9,8,12,11,2,5] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step240384 : Forces 13 101 12 [3,1,0,6,0,10,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step335853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335854⟩, True.intro⟩, step335855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157638 : Forces 13 101 11 [3,1,0,6,0,10,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240381⟩, True.intro⟩, step240382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240383⟩, step240384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157639 : Forces 13 101 11 [3,1,0,6,0,0,9,8,10,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40a51c9a239482c518828c2),(2,p 0xc98a48c5209a239482c518828c2),(1,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step157640 : Forces 13 101 11 [3,1,0,6,0,0,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93862 : Forces 13 101 10 [3,1,0,6,0,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157636⟩, True.intro⟩, step157637⟩, step157638⟩, True.intro⟩, True.intro⟩, step157639⟩, step157640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93863 : Forces 13 101 10 [3,1,0,6,0,0,0,8,9,0,2,5] [] Required := by
  refine priced 10001 [(571,p 0x3262923148269a239482c518828c2),(286,p 0x32629231482699e31482c518828c2),(286,p 0x3262922d482699e31482c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step93864 : Forces 13 101 10 [3,1,0,6,0,0,0,8,0,9,2,5] [] Required := by
  refine priced 10003 [(435,p 0x1931282689e31482c518820c2),(435,p 0x192d282689e314824418820c2),(652,p 0x1725282279a294824418820c2),(2826,p 0x79a294a)] ?_
  decide +kernel

theorem step45770 : Forces 13 101 9 [3,1,0,6,0,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step93858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93859⟩, True.intro⟩, step93860⟩, step93861⟩, step93862⟩, True.intro⟩, step93863⟩, step93864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45771 : Forces 13 101 9 [3,1,0,6,0,0,0,0,8,0,2,5] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca69a239482c518828c2),(666,p 0x64c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step45772 : Forces 13 101 9 [3,1,0,6,0,0,0,0,0,8,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2e9a279a294824418820c2),(3333,p 0x9a279a294a),(1667,p 0x2279a294a)] ?_
  decide +kernel

theorem step45773 : Forces 13 101 9 [3,1,0,0,6,0,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45774 : Forces 13 101 9 [3,1,8,0,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x6574d13c731458841842082102),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step45775 : Forces 13 101 9 [3,1,0,8,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0x6596534c831439882c518828c2),(741,p 0x6595d344831439882c518828c2),(370,p 0xba689e318c)] ?_
  decide +kernel

theorem step93865 : Forces 13 101 10 [3,1,0,0,6,8,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step93866 : Forces 13 101 10 [3,1,9,0,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step93867 : Forces 13 101 10 [3,1,0,9,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb2992730839439c82c518828c2),(741,p 0x32cae990730839439c82c518828c2),(370,p 0x2e9a239ce)] ?_
  decide +kernel

theorem step157641 : Forces 13 101 11 [3,1,0,0,6,8,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157642 : Forces 13 101 11 [3,1,10,0,6,8,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240385 : Forces 13 101 12 [3,1,0,10,6,8,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240386 : Forces 13 101 12 [3,1,11,10,6,8,9,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step335857 : Forces 13 101 13 [3,1,0,10,6,8,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335858 : Forces 13 101 13 [3,1,12,10,6,8,9,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step335859 : Forces 13 101 13 [3,1,0,10,6,8,9,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step335860 : Forces 13 101 13 [3,1,0,10,6,8,9,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240387 : Forces 13 101 12 [3,1,0,10,6,8,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step335857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335859⟩, step335860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335861 : Forces 13 101 13 [3,1,0,10,6,8,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335862 : Forces 13 101 13 [3,1,12,10,6,8,9,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step335863 : Forces 13 101 13 [3,1,0,10,6,8,9,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step335864 : Forces 13 101 13 [3,1,0,10,6,8,9,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240388 : Forces 13 101 12 [3,1,0,10,6,8,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step335861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335863⟩, True.intro⟩, step335864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240389 : Forces 13 101 12 [3,1,0,10,6,8,9,0,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step157643 : Forces 13 101 11 [3,1,0,10,6,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240387⟩, step240388⟩, step240389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240390 : Forces 13 101 12 [3,1,0,0,6,8,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240391 : Forces 13 101 12 [3,1,11,0,6,8,9,10,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step240392 : Forces 13 101 12 [3,1,0,11,6,8,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335865 : Forces 13 101 13 [3,1,0,0,6,8,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335866 : Forces 13 101 13 [3,1,12,0,6,8,9,10,11,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step335867 : Forces 13 101 13 [3,1,0,12,6,8,9,10,11,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335868 : Forces 13 101 13 [3,1,0,0,6,8,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240393 : Forces 13 101 12 [3,1,0,0,6,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step335865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335866⟩, step335867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240394 : Forces 13 101 12 [3,1,0,0,6,8,9,10,0,11,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step157644 : Forces 13 101 11 [3,1,0,0,6,8,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240391⟩, step240392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240393⟩, step240394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240395 : Forces 13 101 12 [3,1,0,0,6,8,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240396 : Forces 13 101 12 [3,1,11,0,6,8,9,0,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(3,p 0x16a5084202108)] ?_
  decide +kernel

theorem step240397 : Forces 13 101 12 [3,1,0,11,6,8,9,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335869 : Forces 13 101 13 [3,1,0,0,6,8,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443423 : Forces 13 101 16 [3,1,12,0,6,8,9,11,10,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443424 : Forces 13 101 16 [3,1,12,15,6,8,9,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step443425 : Forces 13 101 16 [3,1,12,0,6,8,9,11,10,15,2,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step429605 : Forces 13 101 15 [3,1,12,0,6,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step443423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397219 : Forces 13 101 14 [3,1,12,0,6,8,9,11,10,0,2,5] [] Required := by
  refine advance 4 6 ?_ step429605
  decide +kernel

theorem step335870 : Forces 13 101 13 [3,1,12,0,6,8,9,11,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397219
  decide +kernel

theorem step335871 : Forces 13 101 13 [3,1,0,12,6,8,9,11,10,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335872 : Forces 13 101 13 [3,1,0,0,6,8,9,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240398 : Forces 13 101 12 [3,1,0,0,6,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step335869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335870⟩, step335871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240399 : Forces 13 101 12 [3,1,0,0,6,8,9,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157645 : Forces 13 101 11 [3,1,0,0,6,8,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240396⟩, step240397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240398⟩, True.intro⟩, step240399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157646 : Forces 13 101 11 [3,1,0,0,6,8,9,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93868 : Forces 13 101 10 [3,1,0,0,6,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157642⟩, step157643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157644⟩, step157645⟩, step157646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157647 : Forces 13 101 11 [3,1,0,0,6,8,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157648 : Forces 13 101 11 [3,1,10,0,6,8,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step157649 : Forces 13 101 11 [3,1,0,10,6,8,0,9,0,0,2,5] [] Required := by
  refine priced 5001 [(128,p 0x1964c4a0b92730939441c834618830c2),(385,p 0x1964b4a0990730839439c82c518828c2),(256,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step240400 : Forces 13 101 12 [3,1,0,0,6,8,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240401 : Forces 13 101 12 [3,1,11,0,6,8,10,9,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step335873 : Forces 13 101 13 [3,1,0,11,6,8,10,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335874 : Forces 13 101 13 [3,1,12,11,6,8,10,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step335875 : Forces 13 101 13 [3,1,0,11,6,8,10,9,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335876 : Forces 13 101 13 [3,1,0,11,6,8,10,9,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240402 : Forces 13 101 12 [3,1,0,11,6,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step335873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335875⟩, step335876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335877 : Forces 13 101 13 [3,1,0,0,6,8,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335878 : Forces 13 101 13 [3,1,12,0,6,8,10,9,11,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step335879 : Forces 13 101 13 [3,1,0,12,6,8,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335880 : Forces 13 101 13 [3,1,0,0,6,8,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240403 : Forces 13 101 12 [3,1,0,0,6,8,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step335877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335878⟩, step335879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240404 : Forces 13 101 12 [3,1,0,0,6,8,10,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157650 : Forces 13 101 11 [3,1,0,0,6,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240401⟩, step240402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240403⟩, step240404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240405 : Forces 13 101 12 [3,1,0,0,6,8,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240406 : Forces 13 101 12 [3,1,11,0,6,8,0,9,10,0,2,5] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step240407 : Forces 13 101 12 [3,1,0,11,6,8,0,9,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step240408 : Forces 13 101 12 [3,1,0,0,6,8,11,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240409 : Forces 13 101 12 [3,1,0,0,6,8,0,9,10,11,2,5] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157651 : Forces 13 101 11 [3,1,0,0,6,8,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240406⟩, step240407⟩, True.intro⟩, True.intro⟩, step240408⟩, True.intro⟩, True.intro⟩, step240409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240410 : Forces 13 101 12 [3,1,0,0,6,8,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240411 : Forces 13 101 12 [3,1,11,0,6,8,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240412 : Forces 13 101 12 [3,1,0,11,6,8,0,9,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step240413 : Forces 13 101 12 [3,1,0,0,6,8,11,9,0,10,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step240414 : Forces 13 101 12 [3,1,0,0,6,8,0,9,11,10,2,5] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157652 : Forces 13 101 11 [3,1,0,0,6,8,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240411⟩, step240412⟩, True.intro⟩, True.intro⟩, step240413⟩, True.intro⟩, step240414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93869 : Forces 13 101 10 [3,1,0,0,6,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157648⟩, step157649⟩, True.intro⟩, True.intro⟩, step157650⟩, True.intro⟩, step157651⟩, step157652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157653 : Forces 13 101 11 [3,1,0,0,6,8,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157654 : Forces 13 101 11 [3,1,10,0,6,8,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240415 : Forces 13 101 12 [3,1,0,10,6,8,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240416 : Forces 13 101 12 [3,1,11,10,6,8,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step335881 : Forces 13 101 13 [3,1,0,10,6,8,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335882 : Forces 13 101 13 [3,1,12,10,6,8,11,0,9,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step335883 : Forces 13 101 13 [3,1,0,10,6,8,11,12,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step335884 : Forces 13 101 13 [3,1,0,10,6,8,11,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240417 : Forces 13 101 12 [3,1,0,10,6,8,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335883⟩, True.intro⟩, step335884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240418 : Forces 13 101 12 [3,1,0,10,6,8,0,11,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step240419 : Forces 13 101 12 [3,1,0,10,6,8,0,0,9,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step157655 : Forces 13 101 11 [3,1,0,10,6,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240417⟩, step240418⟩, True.intro⟩, step240419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240420 : Forces 13 101 12 [3,1,0,0,6,8,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240421 : Forces 13 101 12 [3,1,11,0,6,8,10,0,9,0,2,5] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(3,p 0x16a5084202108)] ?_
  decide +kernel

theorem step335885 : Forces 13 101 13 [3,1,0,11,6,8,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335886 : Forces 13 101 13 [3,1,12,11,6,8,10,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step397220 : Forces 13 101 14 [3,1,0,11,6,8,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397221 : Forces 13 101 14 [3,1,13,11,6,8,10,12,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step397222 : Forces 13 101 14 [3,1,0,11,6,8,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step335887 : Forces 13 101 13 [3,1,0,11,6,8,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335888 : Forces 13 101 13 [3,1,0,11,6,8,10,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240422 : Forces 13 101 12 [3,1,0,11,6,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335887⟩, True.intro⟩, step335888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335889 : Forces 13 101 13 [3,1,0,0,6,8,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443426 : Forces 13 101 16 [3,1,12,0,6,8,10,11,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443427 : Forces 13 101 16 [3,1,12,15,6,8,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443428 : Forces 13 101 16 [3,1,12,0,6,8,10,11,9,15,2,5] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step429606 : Forces 13 101 15 [3,1,12,0,6,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step443426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397223 : Forces 13 101 14 [3,1,12,0,6,8,10,11,9,0,2,5] [] Required := by
  refine advance 4 6 ?_ step429606
  decide +kernel

theorem step335890 : Forces 13 101 13 [3,1,12,0,6,8,10,11,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397223
  decide +kernel

theorem step335891 : Forces 13 101 13 [3,1,0,12,6,8,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335892 : Forces 13 101 13 [3,1,0,0,6,8,10,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240423 : Forces 13 101 12 [3,1,0,0,6,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step335889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335890⟩, step335891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240424 : Forces 13 101 12 [3,1,0,0,6,8,10,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157656 : Forces 13 101 11 [3,1,0,0,6,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240421⟩, step240422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240423⟩, True.intro⟩, step240424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240425 : Forces 13 101 12 [3,1,0,0,6,8,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240426 : Forces 13 101 12 [3,1,11,0,6,8,0,10,9,0,2,5] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step240427 : Forces 13 101 12 [3,1,0,11,6,8,0,10,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step240428 : Forces 13 101 12 [3,1,0,0,6,8,11,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240429 : Forces 13 101 12 [3,1,0,0,6,8,0,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157657 : Forces 13 101 11 [3,1,0,0,6,8,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240426⟩, step240427⟩, True.intro⟩, True.intro⟩, step240428⟩, True.intro⟩, True.intro⟩, step240429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157658 : Forces 13 101 11 [3,1,0,0,6,8,0,0,9,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93870 : Forces 13 101 10 [3,1,0,0,6,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157654⟩, step157655⟩, True.intro⟩, True.intro⟩, step157656⟩, step157657⟩, True.intro⟩, step157658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93871 : Forces 13 101 10 [3,1,0,0,6,8,0,0,0,9,2,5] [] Required := by
  refine priced 10000 [(909,p 0xba688e730b1c318818c2),(909,p 0x9a278e730b1c318818c2),(909,p 0x2688e738b1c318818c2),(909,p 0x1344739c48e18c4),(3637,p 0x1344739c2108)] ?_
  decide +kernel

theorem step45776 : Forces 13 101 9 [3,1,0,0,6,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93866⟩, step93867⟩, True.intro⟩, True.intro⟩, step93868⟩, step93869⟩, step93870⟩, step93871⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
