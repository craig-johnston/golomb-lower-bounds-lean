import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32930 : Forces 13 101 9 [1,3,0,0,0,6,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128357 : Forces 13 101 11 [1,3,8,0,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step128358 : Forces 13 101 11 [1,3,8,10,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step128359 : Forces 13 101 11 [1,3,8,0,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step128360 : Forces 13 101 11 [1,3,8,0,0,6,10,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step128361 : Forces 13 101 11 [1,3,8,0,0,6,0,5,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step371743 : Forces 13 101 14 [1,3,8,0,0,6,0,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step371744 : Forces 13 101 14 [1,3,8,13,0,6,0,5,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step371745 : Forces 13 101 14 [1,3,8,0,13,6,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step371746 : Forces 13 101 14 [1,3,8,0,0,6,13,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step371747 : Forces 13 101 14 [1,3,8,0,0,6,0,5,13,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step293432 : Forces 13 101 13 [1,3,8,0,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371744⟩, step371745⟩, True.intro⟩, step371746⟩, True.intro⟩, step371747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202862 : Forces 13 101 12 [1,3,8,0,0,6,0,5,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step293432
  decide +kernel

theorem step128362 : Forces 13 101 11 [1,3,8,0,0,6,0,5,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step202862
  decide +kernel

theorem step70632 : Forces 13 101 10 [1,3,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128358⟩, step128359⟩, True.intro⟩, step128360⟩, True.intro⟩, step128361⟩, step128362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32931 : Forces 13 101 9 [1,3,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70632
  decide +kernel

theorem step128363 : Forces 13 101 11 [1,3,0,8,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202863 : Forces 13 101 12 [1,3,10,8,0,6,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step202864 : Forces 13 101 12 [1,3,10,8,11,6,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step202865 : Forces 13 101 12 [1,3,10,8,0,6,11,5,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step293433 : Forces 13 101 13 [1,3,10,8,0,6,0,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step293434 : Forces 13 101 13 [1,3,10,8,12,6,0,5,11,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step293435 : Forces 13 101 13 [1,3,10,8,0,6,12,5,11,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step293436 : Forces 13 101 13 [1,3,10,8,0,6,0,5,11,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step202866 : Forces 13 101 12 [1,3,10,8,0,6,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293434⟩, True.intro⟩, step293435⟩, True.intro⟩, True.intro⟩, step293436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202867 : Forces 13 101 12 [1,3,10,8,0,6,0,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step128364 : Forces 13 101 11 [1,3,10,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202864⟩, True.intro⟩, step202865⟩, True.intro⟩, step202866⟩, step202867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202868 : Forces 13 101 12 [1,3,0,8,10,6,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202869 : Forces 13 101 12 [1,3,11,8,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step202870 : Forces 13 101 12 [1,3,0,8,10,6,11,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step202871 : Forces 13 101 12 [1,3,0,8,10,6,0,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step202872 : Forces 13 101 12 [1,3,0,8,10,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step128365 : Forces 13 101 11 [1,3,0,8,10,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202870⟩, True.intro⟩, step202871⟩, step202872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202873 : Forces 13 101 12 [1,3,0,8,0,6,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202874 : Forces 13 101 12 [1,3,11,8,0,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293437 : Forces 13 101 13 [1,3,0,8,11,6,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293438 : Forces 13 101 13 [1,3,12,8,11,6,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293439 : Forces 13 101 13 [1,3,0,8,11,6,10,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293440 : Forces 13 101 13 [1,3,0,8,11,6,10,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202875 : Forces 13 101 12 [1,3,0,8,11,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293439⟩, step293440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202876 : Forces 13 101 12 [1,3,0,8,0,6,10,5,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step293441 : Forces 13 101 13 [1,3,0,8,0,6,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293442 : Forces 13 101 13 [1,3,12,8,0,6,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step293443 : Forces 13 101 13 [1,3,0,8,12,6,10,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step371748 : Forces 13 101 14 [1,3,0,8,0,6,10,5,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step371749 : Forces 13 101 14 [1,3,13,8,0,6,10,5,12,11,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371750 : Forces 13 101 14 [1,3,0,8,13,6,10,5,12,11,7,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step293444 : Forces 13 101 13 [1,3,0,8,0,6,10,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step371748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371749⟩, True.intro⟩, step371750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202877 : Forces 13 101 12 [1,3,0,8,0,6,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293442⟩, True.intro⟩, step293443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128366 : Forces 13 101 11 [1,3,0,8,0,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202874⟩, True.intro⟩, step202875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202876⟩, step202877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202878 : Forces 13 101 12 [1,3,0,8,0,6,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202879 : Forces 13 101 12 [1,3,11,8,0,6,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293445 : Forces 13 101 13 [1,3,0,8,11,6,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293446 : Forces 13 101 13 [1,3,12,8,11,6,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293447 : Forces 13 101 13 [1,3,0,8,11,6,12,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step293448 : Forces 13 101 13 [1,3,0,8,11,6,0,5,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step202880 : Forces 13 101 12 [1,3,0,8,11,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293447⟩, True.intro⟩, True.intro⟩, step293448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293449 : Forces 13 101 13 [1,3,0,8,0,6,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293450 : Forces 13 101 13 [1,3,12,8,0,6,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293451 : Forces 13 101 13 [1,3,0,8,12,6,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293452 : Forces 13 101 13 [1,3,0,8,0,6,11,5,10,12,7,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step202881 : Forces 13 101 12 [1,3,0,8,0,6,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293450⟩, True.intro⟩, step293451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293453 : Forces 13 101 13 [1,3,0,8,0,6,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293454 : Forces 13 101 13 [1,3,12,8,0,6,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step293455 : Forces 13 101 13 [1,3,0,8,12,6,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step293456 : Forces 13 101 13 [1,3,0,8,0,6,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step202882 : Forces 13 101 12 [1,3,0,8,0,6,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step293453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293454⟩, True.intro⟩, step293455⟩, True.intro⟩, step293456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128367 : Forces 13 101 11 [1,3,0,8,0,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202879⟩, True.intro⟩, step202880⟩, True.intro⟩, step202881⟩, True.intro⟩, True.intro⟩, step202882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202883 : Forces 13 101 12 [1,3,0,8,0,6,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202884 : Forces 13 101 12 [1,3,11,8,0,6,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step202885 : Forces 13 101 12 [1,3,0,8,11,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step202886 : Forces 13 101 12 [1,3,0,8,0,6,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step293457 : Forces 13 101 13 [1,3,0,8,0,6,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293458 : Forces 13 101 13 [1,3,12,8,0,6,0,5,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293459 : Forces 13 101 13 [1,3,0,8,12,6,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step293460 : Forces 13 101 13 [1,3,0,8,0,6,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202887 : Forces 13 101 12 [1,3,0,8,0,6,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step293457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293458⟩, True.intro⟩, step293459⟩, True.intro⟩, step293460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128368 : Forces 13 101 11 [1,3,0,8,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202884⟩, True.intro⟩, step202885⟩, True.intro⟩, step202886⟩, True.intro⟩, step202887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70633 : Forces 13 101 10 [1,3,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128364⟩, True.intro⟩, step128365⟩, True.intro⟩, step128366⟩, True.intro⟩, step128367⟩, step128368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32932 : Forces 13 101 9 [1,3,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70633
  decide +kernel

theorem step128369 : Forces 13 101 11 [1,3,0,0,8,6,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128370 : Forces 13 101 11 [1,3,10,0,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step202888 : Forces 13 101 12 [1,3,0,10,8,6,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202889 : Forces 13 101 12 [1,3,11,10,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step293461 : Forces 13 101 13 [1,3,0,10,8,6,11,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293462 : Forces 13 101 13 [1,3,12,10,8,6,11,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293463 : Forces 13 101 13 [1,3,0,10,8,6,11,5,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step371751 : Forces 13 101 14 [1,3,0,10,8,6,11,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371752 : Forces 13 101 14 [1,3,13,10,8,6,11,5,0,12,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371753 : Forces 13 101 14 [1,3,0,10,8,6,11,5,13,12,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step293464 : Forces 13 101 13 [1,3,0,10,8,6,11,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step371751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202890 : Forces 13 101 12 [1,3,0,10,8,6,11,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293463⟩, step293464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293465 : Forces 13 101 13 [1,3,0,10,8,6,0,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293466 : Forces 13 101 13 [1,3,12,10,8,6,0,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293467 : Forces 13 101 13 [1,3,0,10,8,6,12,5,11,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step371754 : Forces 13 101 14 [1,3,0,10,8,6,0,5,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371755 : Forces 13 101 14 [1,3,13,10,8,6,0,5,11,12,7,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step371756 : Forces 13 101 14 [1,3,0,10,8,6,13,5,11,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step293468 : Forces 13 101 13 [1,3,0,10,8,6,0,5,11,12,7,2] [] Required := by
  refine splitGap ?_ step371754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202891 : Forces 13 101 12 [1,3,0,10,8,6,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293467⟩, True.intro⟩, True.intro⟩, step293468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202892 : Forces 13 101 12 [1,3,0,10,8,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step128371 : Forces 13 101 11 [1,3,0,10,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202890⟩, True.intro⟩, step202891⟩, step202892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202893 : Forces 13 101 12 [1,3,0,0,8,6,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202894 : Forces 13 101 12 [1,3,11,0,8,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293469 : Forces 13 101 13 [1,3,0,11,8,6,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293470 : Forces 13 101 13 [1,3,12,11,8,6,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371757 : Forces 13 101 14 [1,3,0,11,8,6,10,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371758 : Forces 13 101 14 [1,3,13,11,8,6,10,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371759 : Forces 13 101 14 [1,3,0,11,8,6,10,5,12,13,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step293471 : Forces 13 101 13 [1,3,0,11,8,6,10,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293472 : Forces 13 101 13 [1,3,0,11,8,6,10,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202895 : Forces 13 101 12 [1,3,0,11,8,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293471⟩, step293472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202896 : Forces 13 101 12 [1,3,0,0,8,6,10,5,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step293473 : Forces 13 101 13 [1,3,0,0,8,6,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step293474 : Forces 13 101 13 [1,3,12,0,8,6,10,5,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293475 : Forces 13 101 13 [1,3,0,12,8,6,10,5,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step293476 : Forces 13 101 13 [1,3,0,0,8,6,10,5,12,11,7,2] [] Required := by
  refine priced 5001 [(139,p 0x1134618830c2),(833,p 0xd1c318818c2),(278,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step202897 : Forces 13 101 12 [1,3,0,0,8,6,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293474⟩, step293475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128372 : Forces 13 101 11 [1,3,0,0,8,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202894⟩, step202895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202896⟩, step202897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202898 : Forces 13 101 12 [1,3,0,0,8,6,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202899 : Forces 13 101 12 [1,3,11,0,8,6,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293477 : Forces 13 101 13 [1,3,0,11,8,6,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293478 : Forces 13 101 13 [1,3,12,11,8,6,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step371760 : Forces 13 101 14 [1,3,0,11,8,6,12,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371761 : Forces 13 101 14 [1,3,13,11,8,6,12,5,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step371762 : Forces 13 101 14 [1,3,0,11,8,6,12,5,10,13,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step293479 : Forces 13 101 13 [1,3,0,11,8,6,12,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293480 : Forces 13 101 13 [1,3,0,11,8,6,0,5,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step202900 : Forces 13 101 12 [1,3,0,11,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293479⟩, True.intro⟩, True.intro⟩, step293480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293481 : Forces 13 101 13 [1,3,0,0,8,6,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293482 : Forces 13 101 13 [1,3,12,0,8,6,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293483 : Forces 13 101 13 [1,3,0,12,8,6,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293484 : Forces 13 101 13 [1,3,0,0,8,6,11,5,10,12,7,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step202901 : Forces 13 101 12 [1,3,0,0,8,6,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293482⟩, step293483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293485 : Forces 13 101 13 [1,3,0,0,8,6,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293486 : Forces 13 101 13 [1,3,12,0,8,6,0,5,10,11,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293487 : Forces 13 101 13 [1,3,0,12,8,6,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step293488 : Forces 13 101 13 [1,3,0,0,8,6,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step202902 : Forces 13 101 12 [1,3,0,0,8,6,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step293485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293486⟩, step293487⟩, True.intro⟩, True.intro⟩, step293488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128373 : Forces 13 101 11 [1,3,0,0,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202899⟩, step202900⟩, True.intro⟩, True.intro⟩, step202901⟩, True.intro⟩, True.intro⟩, step202902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202903 : Forces 13 101 12 [1,3,0,0,8,6,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step202904 : Forces 13 101 12 [1,3,11,0,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step202905 : Forces 13 101 12 [1,3,0,11,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step202906 : Forces 13 101 12 [1,3,0,0,8,6,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step293489 : Forces 13 101 13 [1,3,0,0,8,6,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293490 : Forces 13 101 13 [1,3,12,0,8,6,0,5,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293491 : Forces 13 101 13 [1,3,0,12,8,6,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step293492 : Forces 13 101 13 [1,3,0,0,8,6,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202907 : Forces 13 101 12 [1,3,0,0,8,6,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step293489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293490⟩, step293491⟩, True.intro⟩, True.intro⟩, step293492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128374 : Forces 13 101 11 [1,3,0,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202904⟩, step202905⟩, True.intro⟩, True.intro⟩, step202906⟩, True.intro⟩, step202907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70634 : Forces 13 101 10 [1,3,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128370⟩, step128371⟩, True.intro⟩, True.intro⟩, step128372⟩, True.intro⟩, step128373⟩, step128374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32933 : Forces 13 101 9 [1,3,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70634
  decide +kernel

theorem step128375 : Forces 13 101 11 [1,3,0,0,0,6,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step128376 : Forces 13 101 11 [1,3,10,0,0,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202908 : Forces 13 101 12 [1,3,0,10,0,6,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202909 : Forces 13 101 12 [1,3,11,10,0,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step293493 : Forces 13 101 13 [1,3,0,10,11,6,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293494 : Forces 13 101 13 [1,3,12,10,11,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step293495 : Forces 13 101 13 [1,3,0,10,11,6,8,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293496 : Forces 13 101 13 [1,3,0,10,11,6,8,5,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step202910 : Forces 13 101 12 [1,3,0,10,11,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293495⟩, step293496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293497 : Forces 13 101 13 [1,3,0,10,0,6,8,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293498 : Forces 13 101 13 [1,3,12,10,0,6,8,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step436941 : Forces 13 101 16 [1,3,0,10,12,6,8,5,11,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436942 : Forces 13 101 16 [1,3,15,10,12,6,8,5,11,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436943 : Forces 13 101 16 [1,3,0,10,12,6,8,5,11,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step415430 : Forces 13 101 15 [1,3,0,10,12,6,8,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step436941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371763 : Forces 13 101 14 [1,3,0,10,12,6,8,5,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step415430
  decide +kernel

theorem step293499 : Forces 13 101 13 [1,3,0,10,12,6,8,5,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step371763
  decide +kernel

theorem step293500 : Forces 13 101 13 [1,3,0,10,0,6,8,5,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step202911 : Forces 13 101 12 [1,3,0,10,0,6,8,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293498⟩, True.intro⟩, step293499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293501 : Forces 13 101 13 [1,3,0,10,0,6,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293502 : Forces 13 101 13 [1,3,12,10,0,6,8,5,0,11,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step293503 : Forces 13 101 13 [1,3,0,10,12,6,8,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step293504 : Forces 13 101 13 [1,3,0,10,0,6,8,5,12,11,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step202912 : Forces 13 101 12 [1,3,0,10,0,6,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293502⟩, True.intro⟩, step293503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128377 : Forces 13 101 11 [1,3,0,10,0,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202909⟩, True.intro⟩, step202910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202911⟩, step202912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202913 : Forces 13 101 12 [1,3,0,0,10,6,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202914 : Forces 13 101 12 [1,3,11,0,10,6,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step293505 : Forces 13 101 13 [1,3,0,11,10,6,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293506 : Forces 13 101 13 [1,3,12,11,10,6,8,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step436944 : Forces 13 101 16 [1,3,0,11,10,6,8,5,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436945 : Forces 13 101 16 [1,3,15,11,10,6,8,5,12,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436946 : Forces 13 101 16 [1,3,0,11,10,6,8,5,12,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step415431 : Forces 13 101 15 [1,3,0,11,10,6,8,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step436944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371764 : Forces 13 101 14 [1,3,0,11,10,6,8,5,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step415431
  decide +kernel

theorem step293507 : Forces 13 101 13 [1,3,0,11,10,6,8,5,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step371764
  decide +kernel

theorem step293508 : Forces 13 101 13 [1,3,0,11,10,6,8,5,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step202915 : Forces 13 101 12 [1,3,0,11,10,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293507⟩, step293508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202916 : Forces 13 101 12 [1,3,0,0,10,6,8,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step293509 : Forces 13 101 13 [1,3,0,0,10,6,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step293510 : Forces 13 101 13 [1,3,12,0,10,6,8,5,0,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step436947 : Forces 13 101 16 [1,3,0,12,10,6,8,5,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436948 : Forces 13 101 16 [1,3,15,12,10,6,8,5,0,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436949 : Forces 13 101 16 [1,3,0,12,10,6,8,5,15,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step415432 : Forces 13 101 15 [1,3,0,12,10,6,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step436947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371765 : Forces 13 101 14 [1,3,0,12,10,6,8,5,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step415432
  decide +kernel

theorem step293511 : Forces 13 101 13 [1,3,0,12,10,6,8,5,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step371765
  decide +kernel

theorem step293512 : Forces 13 101 13 [1,3,0,0,10,6,8,5,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step202917 : Forces 13 101 12 [1,3,0,0,10,6,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293510⟩, step293511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128378 : Forces 13 101 11 [1,3,0,0,10,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202914⟩, step202915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202916⟩, step202917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202918 : Forces 13 101 12 [1,3,0,0,0,6,8,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202919 : Forces 13 101 12 [1,3,11,0,0,6,8,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293513 : Forces 13 101 13 [1,3,0,11,0,6,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293514 : Forces 13 101 13 [1,3,12,11,0,6,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293515 : Forces 13 101 13 [1,3,0,11,12,6,8,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step293516 : Forces 13 101 13 [1,3,0,11,0,6,8,5,10,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step202920 : Forces 13 101 12 [1,3,0,11,0,6,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293514⟩, True.intro⟩, step293515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293517 : Forces 13 101 13 [1,3,0,0,11,6,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293518 : Forces 13 101 13 [1,3,12,0,11,6,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293519 : Forces 13 101 13 [1,3,0,12,11,6,8,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step293520 : Forces 13 101 13 [1,3,0,0,11,6,8,5,10,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step202921 : Forces 13 101 12 [1,3,0,0,11,6,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293518⟩, step293519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202922 : Forces 13 101 12 [1,3,0,0,0,6,8,5,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step128379 : Forces 13 101 11 [1,3,0,0,0,6,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202919⟩, step202920⟩, step202921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128380 : Forces 13 101 11 [1,3,0,0,0,6,8,5,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70635 : Forces 13 101 10 [1,3,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128376⟩, step128377⟩, step128378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128379⟩, step128380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32934 : Forces 13 101 9 [1,3,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70635
  decide +kernel

theorem step128381 : Forces 13 101 11 [1,3,0,0,0,6,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128382 : Forces 13 101 11 [1,3,10,0,0,6,0,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step202923 : Forces 13 101 12 [1,3,0,10,0,6,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293521 : Forces 13 101 13 [1,3,11,10,0,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446085 : Forces 13 101 17 [1,3,11,10,12,6,0,5,8,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446086 : Forces 13 101 17 [1,3,11,10,12,6,16,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step446087 : Forces 13 101 17 [1,3,11,10,12,6,0,5,8,16,7,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step436950 : Forces 13 101 16 [1,3,11,10,12,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step446085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446086⟩, True.intro⟩, True.intro⟩, step446087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415433 : Forces 13 101 15 [1,3,11,10,12,6,0,5,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step436950
  decide +kernel

theorem step371766 : Forces 13 101 14 [1,3,11,10,12,6,0,5,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step415433
  decide +kernel

theorem step293522 : Forces 13 101 13 [1,3,11,10,12,6,0,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371766
  decide +kernel

theorem step293523 : Forces 13 101 13 [1,3,11,10,0,6,12,5,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step293524 : Forces 13 101 13 [1,3,11,10,0,6,0,5,8,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step202924 : Forces 13 101 12 [1,3,11,10,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293522⟩, True.intro⟩, step293523⟩, True.intro⟩, True.intro⟩, step293524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293525 : Forces 13 101 13 [1,3,0,10,11,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415434 : Forces 13 101 15 [1,3,12,10,11,6,0,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415435 : Forces 13 101 15 [1,3,12,10,11,6,14,5,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step415436 : Forces 13 101 15 [1,3,12,10,11,6,0,5,8,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step371767 : Forces 13 101 14 [1,3,12,10,11,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415435⟩, True.intro⟩, True.intro⟩, step415436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293526 : Forces 13 101 13 [1,3,12,10,11,6,0,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371767
  decide +kernel

theorem step293527 : Forces 13 101 13 [1,3,0,10,11,6,12,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step293528 : Forces 13 101 13 [1,3,0,10,11,6,0,5,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step202925 : Forces 13 101 12 [1,3,0,10,11,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293527⟩, True.intro⟩, True.intro⟩, step293528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293529 : Forces 13 101 13 [1,3,0,10,0,6,11,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293530 : Forces 13 101 13 [1,3,12,10,0,6,11,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293531 : Forces 13 101 13 [1,3,0,10,12,6,11,5,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step293532 : Forces 13 101 13 [1,3,0,10,0,6,11,5,8,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step202926 : Forces 13 101 12 [1,3,0,10,0,6,11,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293530⟩, True.intro⟩, step293531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202927 : Forces 13 101 12 [1,3,0,10,0,6,0,5,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128383 : Forces 13 101 11 [1,3,0,10,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202924⟩, True.intro⟩, step202925⟩, True.intro⟩, step202926⟩, True.intro⟩, True.intro⟩, step202927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202928 : Forces 13 101 12 [1,3,0,0,10,6,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step293533 : Forces 13 101 13 [1,3,11,0,10,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step449682 : Forces 13 101 18 [1,3,11,12,10,6,0,5,8,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449683 : Forces 13 101 18 [1,3,11,12,10,6,17,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step449684 : Forces 13 101 18 [1,3,11,12,10,6,0,5,8,17,7,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step446088 : Forces 13 101 17 [1,3,11,12,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step449682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449683⟩, True.intro⟩, True.intro⟩, step449684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436951 : Forces 13 101 16 [1,3,11,12,10,6,0,5,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step446088
  decide +kernel

theorem step415437 : Forces 13 101 15 [1,3,11,12,10,6,0,5,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step436951
  decide +kernel

theorem step371768 : Forces 13 101 14 [1,3,11,12,10,6,0,5,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step415437
  decide +kernel

theorem step293534 : Forces 13 101 13 [1,3,11,12,10,6,0,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371768
  decide +kernel

theorem step293535 : Forces 13 101 13 [1,3,11,0,10,6,12,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449685 : Forces 13 101 18 [1,3,11,0,10,6,0,5,8,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449686 : Forces 13 101 18 [1,3,11,17,10,6,0,5,8,12,7,2] [] Required := by
  refine collision 3 5 8 11 27 ?_
  decide +kernel

theorem step450613 : Forces 13 101 19 [1,3,11,0,10,6,17,5,8,12,7,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450614 : Forces 13 101 19 [1,3,11,18,10,6,17,5,8,12,7,2] [] Required := by
  refine collision 2 4 8 12 29 ?_
  decide +kernel

theorem step449687 : Forces 13 101 18 [1,3,11,0,10,6,17,5,8,12,7,2] [] Required := by
  refine splitGap ?_ step450613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446089 : Forces 13 101 17 [1,3,11,0,10,6,0,5,8,12,7,2] [] Required := by
  refine splitGap ?_ step449685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449686⟩, True.intro⟩, True.intro⟩, step449687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436952 : Forces 13 101 16 [1,3,11,0,10,6,0,5,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step446089
  decide +kernel

theorem step415438 : Forces 13 101 15 [1,3,11,0,10,6,0,5,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step436952
  decide +kernel

theorem step371769 : Forces 13 101 14 [1,3,11,0,10,6,0,5,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step415438
  decide +kernel

theorem step293536 : Forces 13 101 13 [1,3,11,0,10,6,0,5,8,12,7,2] [] Required := by
  refine advance 7 9 ?_ step371769
  decide +kernel

theorem step202929 : Forces 13 101 12 [1,3,11,0,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293534⟩, True.intro⟩, True.intro⟩, step293535⟩, True.intro⟩, True.intro⟩, step293536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293537 : Forces 13 101 13 [1,3,0,11,10,6,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293538 : Forces 13 101 13 [1,3,12,11,10,6,0,5,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415439 : Forces 13 101 15 [1,3,0,11,10,6,12,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415440 : Forces 13 101 15 [1,3,14,11,10,6,12,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415441 : Forces 13 101 15 [1,3,0,11,10,6,12,5,8,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step371770 : Forces 13 101 14 [1,3,0,11,10,6,12,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293539 : Forces 13 101 13 [1,3,0,11,10,6,12,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371770
  decide +kernel

theorem step293540 : Forces 13 101 13 [1,3,0,11,10,6,0,5,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step202930 : Forces 13 101 12 [1,3,0,11,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293539⟩, True.intro⟩, True.intro⟩, step293540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202931 : Forces 13 101 12 [1,3,0,0,10,6,11,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step293541 : Forces 13 101 13 [1,3,0,0,10,6,0,5,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293542 : Forces 13 101 13 [1,3,12,0,10,6,0,5,8,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step293543 : Forces 13 101 13 [1,3,0,12,10,6,0,5,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step293544 : Forces 13 101 13 [1,3,0,0,10,6,12,5,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step202932 : Forces 13 101 12 [1,3,0,0,10,6,0,5,8,11,7,2] [] Required := by
  refine splitGap ?_ step293541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293542⟩, step293543⟩, True.intro⟩, True.intro⟩, step293544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128384 : Forces 13 101 11 [1,3,0,0,10,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202929⟩, step202930⟩, True.intro⟩, True.intro⟩, step202931⟩, True.intro⟩, True.intro⟩, step202932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202933 : Forces 13 101 12 [1,3,0,0,0,6,10,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202934 : Forces 13 101 12 [1,3,11,0,0,6,10,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293545 : Forces 13 101 13 [1,3,0,11,0,6,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293546 : Forces 13 101 13 [1,3,12,11,0,6,10,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step293547 : Forces 13 101 13 [1,3,0,11,12,6,10,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step293548 : Forces 13 101 13 [1,3,0,11,0,6,10,5,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202935 : Forces 13 101 12 [1,3,0,11,0,6,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293546⟩, True.intro⟩, step293547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293549 : Forces 13 101 13 [1,3,0,0,11,6,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293550 : Forces 13 101 13 [1,3,12,0,11,6,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293551 : Forces 13 101 13 [1,3,0,12,11,6,10,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step293552 : Forces 13 101 13 [1,3,0,0,11,6,10,5,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step202936 : Forces 13 101 12 [1,3,0,0,11,6,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293550⟩, step293551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202937 : Forces 13 101 12 [1,3,0,0,0,6,10,5,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step128385 : Forces 13 101 11 [1,3,0,0,0,6,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202934⟩, step202935⟩, step202936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128386 : Forces 13 101 11 [1,3,0,0,0,6,0,5,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step70636 : Forces 13 101 10 [1,3,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step128381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128382⟩, step128383⟩, step128384⟩, True.intro⟩, step128385⟩, True.intro⟩, True.intro⟩, step128386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32935 : Forces 13 101 9 [1,3,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70636
  decide +kernel

theorem step128387 : Forces 13 101 11 [1,3,0,0,0,6,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step202938 : Forces 13 101 12 [1,3,10,0,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step202939 : Forces 13 101 12 [1,3,10,11,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step202940 : Forces 13 101 12 [1,3,10,0,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202941 : Forces 13 101 12 [1,3,10,0,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step202942 : Forces 13 101 12 [1,3,10,0,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e61a58841842082102),(833,p 0x4483986922106)] ?_
  decide +kernel

theorem step128388 : Forces 13 101 11 [1,3,10,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202939⟩, step202940⟩, True.intro⟩, step202941⟩, True.intro⟩, step202942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202943 : Forces 13 101 12 [1,3,0,10,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step202944 : Forces 13 101 12 [1,3,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step202945 : Forces 13 101 12 [1,3,0,10,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202946 : Forces 13 101 12 [1,3,0,10,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step202947 : Forces 13 101 12 [1,3,0,10,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128389 : Forces 13 101 11 [1,3,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202944⟩, True.intro⟩, step202945⟩, True.intro⟩, step202946⟩, True.intro⟩, step202947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202948 : Forces 13 101 12 [1,3,0,0,10,6,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step202949 : Forces 13 101 12 [1,3,11,0,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step293553 : Forces 13 101 13 [1,3,0,11,10,6,0,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293554 : Forces 13 101 13 [1,3,12,11,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step293555 : Forces 13 101 13 [1,3,0,11,10,6,12,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step293556 : Forces 13 101 13 [1,3,0,11,10,6,0,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202950 : Forces 13 101 12 [1,3,0,11,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293555⟩, True.intro⟩, step293556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202951 : Forces 13 101 12 [1,3,0,0,10,6,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step202952 : Forces 13 101 12 [1,3,0,0,10,6,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step128390 : Forces 13 101 11 [1,3,0,0,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202949⟩, step202950⟩, True.intro⟩, True.intro⟩, step202951⟩, True.intro⟩, step202952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128391 : Forces 13 101 11 [1,3,0,0,0,6,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128392 : Forces 13 101 11 [1,3,0,0,0,6,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70637 : Forces 13 101 10 [1,3,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step128387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128388⟩, step128389⟩, step128390⟩, True.intro⟩, step128391⟩, True.intro⟩, step128392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32936 : Forces 13 101 9 [1,3,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step70637
  decide +kernel

theorem step14602 : Forces 13 101 8 [1,3,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step32930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32931⟩, step32932⟩, step32933⟩, True.intro⟩, step32934⟩, True.intro⟩, step32935⟩, step32936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14603 : Forces 13 101 8 [1,3,0,0,0,0,6,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step14604 : Forces 13 101 8 [1,3,7,0,0,0,6,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

end Pure13L101
