import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39541 : Forces 13 101 9 [1,0,0,0,0,4,0,3,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step143189 : Forces 13 101 11 [1,8,0,0,0,4,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step314432 : Forces 13 101 13 [1,8,10,0,0,4,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step422493 : Forces 13 101 15 [1,8,10,12,0,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422494 : Forces 13 101 15 [1,8,10,12,14,4,0,3,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step422495 : Forces 13 101 15 [1,8,10,12,0,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step422496 : Forces 13 101 15 [1,8,10,12,0,4,0,3,14,6,5,2] [] Required := by
  refine collision 1 4 7 12 30 ?_
  decide +kernel

theorem step384850 : Forces 13 101 14 [1,8,10,12,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422494⟩, True.intro⟩, step422495⟩, True.intro⟩, step422496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314433 : Forces 13 101 13 [1,8,10,12,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384850
  decide +kernel

theorem step422497 : Forces 13 101 15 [1,8,10,0,12,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440367 : Forces 13 101 16 [1,8,10,14,12,4,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440368 : Forces 13 101 16 [1,8,10,14,12,4,15,3,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step440369 : Forces 13 101 16 [1,8,10,14,12,4,0,3,15,6,5,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step422498 : Forces 13 101 15 [1,8,10,14,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440368⟩, True.intro⟩, step440369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422499 : Forces 13 101 15 [1,8,10,0,12,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step422500 : Forces 13 101 15 [1,8,10,0,12,4,0,3,14,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102)] ?_
  decide +kernel

theorem step384851 : Forces 13 101 14 [1,8,10,0,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422498⟩, True.intro⟩, True.intro⟩, step422499⟩, True.intro⟩, step422500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314434 : Forces 13 101 13 [1,8,10,0,12,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384851
  decide +kernel

theorem step314435 : Forces 13 101 13 [1,8,10,0,0,4,12,3,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step314436 : Forces 13 101 13 [1,8,10,0,0,4,0,3,12,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step221173 : Forces 13 101 12 [1,8,10,0,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314433⟩, step314434⟩, True.intro⟩, step314435⟩, True.intro⟩, step314436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143190 : Forces 13 101 11 [1,8,10,0,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step221173
  decide +kernel

theorem step314437 : Forces 13 101 13 [1,8,0,10,0,4,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422501 : Forces 13 101 15 [1,8,12,10,0,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step440370 : Forces 13 101 16 [1,8,12,10,14,4,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440371 : Forces 13 101 16 [1,8,12,10,14,4,15,3,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step440372 : Forces 13 101 16 [1,8,12,10,14,4,0,3,15,6,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step422502 : Forces 13 101 15 [1,8,12,10,14,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440371⟩, True.intro⟩, step440372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422503 : Forces 13 101 15 [1,8,12,10,0,4,14,3,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step422504 : Forces 13 101 15 [1,8,12,10,0,4,0,3,14,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step384852 : Forces 13 101 14 [1,8,12,10,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422502⟩, True.intro⟩, step422503⟩, True.intro⟩, step422504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314438 : Forces 13 101 13 [1,8,12,10,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384852
  decide +kernel

theorem step422505 : Forces 13 101 15 [1,8,0,10,12,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422506 : Forces 13 101 15 [1,8,14,10,12,4,0,3,0,6,5,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step440373 : Forces 13 101 16 [1,8,0,10,12,4,14,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440374 : Forces 13 101 16 [1,8,15,10,12,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step440375 : Forces 13 101 16 [1,8,0,10,12,4,14,3,15,6,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step422507 : Forces 13 101 15 [1,8,0,10,12,4,14,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422508 : Forces 13 101 15 [1,8,0,10,12,4,0,3,14,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x44839839ca24418820c2),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step384853 : Forces 13 101 14 [1,8,0,10,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422507⟩, True.intro⟩, step422508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314439 : Forces 13 101 13 [1,8,0,10,12,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384853
  decide +kernel

theorem step314440 : Forces 13 101 13 [1,8,0,10,0,4,12,3,0,6,5,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a0524e252622314824418820c2),(4546,p 0x529418c6)] ?_
  decide +kernel

theorem step314441 : Forces 13 101 13 [1,8,0,10,0,4,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221174 : Forces 13 101 12 [1,8,0,10,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314438⟩, True.intro⟩, step314439⟩, True.intro⟩, step314440⟩, True.intro⟩, step314441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143191 : Forces 13 101 11 [1,8,0,10,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step221174
  decide +kernel

theorem step314442 : Forces 13 101 13 [1,8,0,0,10,4,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step440376 : Forces 13 101 16 [1,8,12,0,10,4,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447759 : Forces 13 101 17 [1,8,12,15,10,4,0,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447760 : Forces 13 101 17 [1,8,12,15,10,4,16,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447761 : Forces 13 101 17 [1,8,12,15,10,4,0,3,16,6,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440377 : Forces 13 101 16 [1,8,12,15,10,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447760⟩, True.intro⟩, step447761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440378 : Forces 13 101 16 [1,8,12,0,10,4,15,3,0,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step440379 : Forces 13 101 16 [1,8,12,0,10,4,0,3,15,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step422509 : Forces 13 101 15 [1,8,12,0,10,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440377⟩, True.intro⟩, True.intro⟩, step440378⟩, True.intro⟩, step440379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384854 : Forces 13 101 14 [1,8,12,0,10,4,0,3,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step422509
  decide +kernel

theorem step314443 : Forces 13 101 13 [1,8,12,0,10,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384854
  decide +kernel

theorem step440380 : Forces 13 101 16 [1,8,0,12,10,4,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447762 : Forces 13 101 17 [1,8,15,12,10,4,0,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447763 : Forces 13 101 17 [1,8,15,12,10,4,16,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447764 : Forces 13 101 17 [1,8,15,12,10,4,0,3,16,6,5,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step440381 : Forces 13 101 16 [1,8,15,12,10,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447763⟩, True.intro⟩, step447764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440382 : Forces 13 101 16 [1,8,0,12,10,4,15,3,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step440383 : Forces 13 101 16 [1,8,0,12,10,4,0,3,15,6,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step422510 : Forces 13 101 15 [1,8,0,12,10,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440382⟩, True.intro⟩, step440383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384855 : Forces 13 101 14 [1,8,0,12,10,4,0,3,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step422510
  decide +kernel

theorem step314444 : Forces 13 101 13 [1,8,0,12,10,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384855
  decide +kernel

theorem step314445 : Forces 13 101 13 [1,8,0,0,10,4,12,3,0,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step314446 : Forces 13 101 13 [1,8,0,0,10,4,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step221175 : Forces 13 101 12 [1,8,0,0,10,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314443⟩, step314444⟩, True.intro⟩, True.intro⟩, step314445⟩, True.intro⟩, step314446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143192 : Forces 13 101 11 [1,8,0,0,10,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step221175
  decide +kernel

theorem step143193 : Forces 13 101 11 [1,8,0,0,0,4,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143194 : Forces 13 101 11 [1,8,0,0,0,4,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82404 : Forces 13 101 10 [1,8,0,0,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step143189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143190⟩, step143191⟩, step143192⟩, True.intro⟩, step143193⟩, True.intro⟩, step143194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39542 : Forces 13 101 9 [1,8,0,0,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step82404
  decide +kernel

theorem step82405 : Forces 13 101 10 [1,0,8,0,0,4,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step314447 : Forces 13 101 13 [1,9,8,0,0,4,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step422511 : Forces 13 101 15 [1,9,8,12,0,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422512 : Forces 13 101 15 [1,9,8,12,14,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422513 : Forces 13 101 15 [1,9,8,12,0,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422514 : Forces 13 101 15 [1,9,8,12,0,4,0,3,14,6,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step384856 : Forces 13 101 14 [1,9,8,12,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422512⟩, True.intro⟩, step422513⟩, True.intro⟩, step422514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314448 : Forces 13 101 13 [1,9,8,12,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384856
  decide +kernel

theorem step422515 : Forces 13 101 15 [1,9,8,0,12,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440384 : Forces 13 101 16 [1,9,8,14,12,4,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440385 : Forces 13 101 16 [1,9,8,14,12,4,15,3,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step440386 : Forces 13 101 16 [1,9,8,14,12,4,0,3,15,6,5,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step422516 : Forces 13 101 15 [1,9,8,14,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440385⟩, True.intro⟩, step440386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422517 : Forces 13 101 15 [1,9,8,0,12,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422518 : Forces 13 101 15 [1,9,8,0,12,4,0,3,14,6,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step384857 : Forces 13 101 14 [1,9,8,0,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422516⟩, True.intro⟩, True.intro⟩, step422517⟩, True.intro⟩, step422518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314449 : Forces 13 101 13 [1,9,8,0,12,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384857
  decide +kernel

theorem step314450 : Forces 13 101 13 [1,9,8,0,0,4,12,3,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step314451 : Forces 13 101 13 [1,9,8,0,0,4,0,3,12,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step221176 : Forces 13 101 12 [1,9,8,0,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314448⟩, step314449⟩, True.intro⟩, step314450⟩, True.intro⟩, step314451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143195 : Forces 13 101 11 [1,9,8,0,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step221176
  decide +kernel

theorem step82406 : Forces 13 101 10 [1,9,8,0,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step143195
  decide +kernel

theorem step143196 : Forces 13 101 11 [1,0,8,9,0,4,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143197 : Forces 13 101 11 [1,10,8,9,0,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143198 : Forces 13 101 11 [1,0,8,9,10,4,0,3,0,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143199 : Forces 13 101 11 [1,0,8,9,0,4,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143200 : Forces 13 101 11 [1,0,8,9,0,4,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82407 : Forces 13 101 10 [1,0,8,9,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step143196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143197⟩, True.intro⟩, True.intro⟩, step143198⟩, True.intro⟩, step143199⟩, True.intro⟩, step143200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82408 : Forces 13 101 10 [1,0,8,0,9,4,0,3,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step82409 : Forces 13 101 10 [1,0,8,0,0,4,9,3,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step82410 : Forces 13 101 10 [1,0,8,0,0,4,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39543 : Forces 13 101 9 [1,0,8,0,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step82405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82406⟩, True.intro⟩, step82407⟩, step82408⟩, True.intro⟩, step82409⟩, True.intro⟩, step82410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82411 : Forces 13 101 10 [1,0,0,8,0,4,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step314452 : Forces 13 101 13 [1,9,0,8,0,4,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422519 : Forces 13 101 15 [1,9,12,8,0,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422520 : Forces 13 101 15 [1,9,12,8,14,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step422521 : Forces 13 101 15 [1,9,12,8,0,4,14,3,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step422522 : Forces 13 101 15 [1,9,12,8,0,4,0,3,14,6,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step384858 : Forces 13 101 14 [1,9,12,8,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422520⟩, True.intro⟩, step422521⟩, True.intro⟩, step422522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314453 : Forces 13 101 13 [1,9,12,8,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384858
  decide +kernel

theorem step422523 : Forces 13 101 15 [1,9,0,8,12,4,0,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422524 : Forces 13 101 15 [1,9,14,8,12,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step440387 : Forces 13 101 16 [1,9,0,8,12,4,14,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440388 : Forces 13 101 16 [1,9,15,8,12,4,14,3,0,6,5,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step440389 : Forces 13 101 16 [1,9,0,8,12,4,14,3,15,6,5,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step422525 : Forces 13 101 15 [1,9,0,8,12,4,14,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422526 : Forces 13 101 15 [1,9,0,8,12,4,0,3,14,6,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step384859 : Forces 13 101 14 [1,9,0,8,12,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422525⟩, True.intro⟩, step422526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314454 : Forces 13 101 13 [1,9,0,8,12,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384859
  decide +kernel

theorem step422527 : Forces 13 101 15 [1,9,0,8,0,4,12,3,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step450111 : Forces 13 101 18 [1,9,14,8,0,4,12,3,0,6,5,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450742 : Forces 13 101 19 [1,9,14,8,17,4,12,3,0,6,5,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450743 : Forces 13 101 19 [1,9,14,8,17,4,12,3,18,6,5,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450112 : Forces 13 101 18 [1,9,14,8,17,4,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step450742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450113 : Forces 13 101 18 [1,9,14,8,0,4,12,3,17,6,5,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step447765 : Forces 13 101 17 [1,9,14,8,0,4,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step450111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440390 : Forces 13 101 16 [1,9,14,8,0,4,12,3,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step447765
  decide +kernel

theorem step422528 : Forces 13 101 15 [1,9,14,8,0,4,12,3,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step440390
  decide +kernel

theorem step422529 : Forces 13 101 15 [1,9,0,8,14,4,12,3,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step422530 : Forces 13 101 15 [1,9,0,8,0,4,12,3,14,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step384860 : Forces 13 101 14 [1,9,0,8,0,4,12,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step422527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422528⟩, True.intro⟩, step422529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314455 : Forces 13 101 13 [1,9,0,8,0,4,12,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384860
  decide +kernel

theorem step314456 : Forces 13 101 13 [1,9,0,8,0,4,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221177 : Forces 13 101 12 [1,9,0,8,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314453⟩, True.intro⟩, step314454⟩, True.intro⟩, step314455⟩, True.intro⟩, step314456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143201 : Forces 13 101 11 [1,9,0,8,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step221177
  decide +kernel

theorem step82412 : Forces 13 101 10 [1,9,0,8,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step143201
  decide +kernel

theorem step143202 : Forces 13 101 11 [1,0,9,8,0,4,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143203 : Forces 13 101 11 [1,10,9,8,0,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143204 : Forces 13 101 11 [1,0,9,8,10,4,0,3,0,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143205 : Forces 13 101 11 [1,0,9,8,0,4,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143206 : Forces 13 101 11 [1,0,9,8,0,4,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82413 : Forces 13 101 10 [1,0,9,8,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step143202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143203⟩, True.intro⟩, True.intro⟩, step143204⟩, True.intro⟩, step143205⟩, True.intro⟩, step143206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82414 : Forces 13 101 10 [1,0,0,8,9,4,0,3,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step82415 : Forces 13 101 10 [1,0,0,8,0,4,9,3,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step82416 : Forces 13 101 10 [1,0,0,8,0,4,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39544 : Forces 13 101 9 [1,0,0,8,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step82411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82412⟩, step82413⟩, True.intro⟩, step82414⟩, True.intro⟩, step82415⟩, True.intro⟩, step82416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82417 : Forces 13 101 10 [1,0,0,0,8,4,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step82418 : Forces 13 101 10 [1,9,0,0,8,4,0,3,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xc98941120e610728d2c318818c2),(2,p 0x1ce71218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step143207 : Forces 13 101 11 [1,0,9,0,8,4,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143208 : Forces 13 101 11 [1,10,9,0,8,4,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143209 : Forces 13 101 11 [1,0,9,10,8,4,0,3,0,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143210 : Forces 13 101 11 [1,0,9,0,8,4,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143211 : Forces 13 101 11 [1,0,9,0,8,4,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82419 : Forces 13 101 10 [1,0,9,0,8,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step143207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143208⟩, True.intro⟩, step143209⟩, True.intro⟩, True.intro⟩, step143210⟩, True.intro⟩, step143211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82420 : Forces 13 101 10 [1,0,0,9,8,4,0,3,0,6,5,2] [] Required := by
  refine priced 9998 [(156,p 0xc98941524e610728839069a3082),(625,p 0xc98941524e61072883906922082),(156,p 0xc98941320e61072883906922082),(1876,p 0x38a1082)] ?_
  decide +kernel

theorem step82421 : Forces 13 101 10 [1,0,0,0,8,4,9,3,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step82422 : Forces 13 101 10 [1,0,0,0,8,4,0,3,9,6,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step39545 : Forces 13 101 9 [1,0,0,0,8,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step82417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82418⟩, step82419⟩, step82420⟩, True.intro⟩, True.intro⟩, step82421⟩, True.intro⟩, step82422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39546 : Forces 13 101 9 [1,0,0,0,0,4,8,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39547 : Forces 13 101 9 [1,0,0,0,0,4,0,3,8,6,5,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17813 : Forces 13 101 8 [1,0,0,0,0,4,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step39541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39542⟩, step39543⟩, step39544⟩, step39545⟩, True.intro⟩, step39546⟩, True.intro⟩, step39547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8251 : Forces 13 101 7 [1,0,0,0,0,4,0,3,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17813
  decide +kernel

theorem step3162 : Forces 13 101 6 [1,0,0,0,0,0,4,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2625025272689e5962882),(1,p 0x32cb24a5025272279a4922082),(1,p 0x1965325281e69638e1882)] ?_
  decide +kernel

theorem step39548 : Forces 13 101 9 [1,5,0,0,0,0,4,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step39549 : Forces 13 101 9 [1,5,8,0,0,0,4,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0xcb2a94940a49c8a258a41842082102),(2,p 0x195494a46962108)] ?_
  decide +kernel

theorem step82423 : Forces 13 101 10 [1,5,0,8,0,0,4,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step82424 : Forces 13 101 10 [1,5,9,8,0,0,4,3,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65954a4a0524e4511ca40a51852882942),(1429,p 0xcb2a92940949c8962948)] ?_
  decide +kernel

theorem step82425 : Forces 13 101 10 [1,5,0,8,9,0,4,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step82426 : Forces 13 101 10 [1,5,0,8,0,9,4,3,0,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x65954a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step82427 : Forces 13 101 10 [1,5,0,8,0,0,4,3,9,0,0,2] [] Required := by
  refine priced 9999 [(556,p 0x659314918a40c51caa2414834518828c2),(277,p 0x659314916a40a51c9a239482c518828c2),(278,p 0x64a528896294824418820c2)] ?_
  decide +kernel

theorem step143212 : Forces 13 101 11 [1,5,0,8,0,0,4,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143213 : Forces 13 101 11 [1,5,10,8,0,0,4,3,0,9,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step143214 : Forces 13 101 11 [1,5,0,8,10,0,4,3,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143215 : Forces 13 101 11 [1,5,0,8,0,10,4,3,0,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622314824418820c2),(834,p 0x19316a2a5250252722314824418820c2)] ?_
  decide +kernel

theorem step143216 : Forces 13 101 11 [1,5,0,8,0,0,4,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step221178 : Forces 13 101 12 [1,5,0,8,0,0,4,3,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221179 : Forces 13 101 12 [1,5,11,8,0,0,4,3,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step221180 : Forces 13 101 12 [1,5,0,8,11,0,4,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step384861 : Forces 13 101 14 [1,5,0,8,0,11,4,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384862 : Forces 13 101 14 [1,5,13,8,0,11,4,3,0,9,10,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step384863 : Forces 13 101 14 [1,5,0,8,13,11,4,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step384864 : Forces 13 101 14 [1,5,0,8,0,11,4,3,13,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step314457 : Forces 13 101 13 [1,5,0,8,0,11,4,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step384861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384862⟩, True.intro⟩, step384863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221181 : Forces 13 101 12 [1,5,0,8,0,11,4,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step314457
  decide +kernel

theorem step221182 : Forces 13 101 12 [1,5,0,8,0,0,4,3,11,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step143217 : Forces 13 101 11 [1,5,0,8,0,0,4,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step221178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221179⟩, True.intro⟩, step221180⟩, step221181⟩, True.intro⟩, True.intro⟩, step221182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82428 : Forces 13 101 10 [1,5,0,8,0,0,4,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step143212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143213⟩, True.intro⟩, step143214⟩, step143215⟩, True.intro⟩, True.intro⟩, step143216⟩, True.intro⟩, step143217⟩, True.intro⟩
  decide +kernel

theorem step143218 : Forces 13 101 11 [1,5,0,8,0,0,4,3,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143219 : Forces 13 101 11 [1,5,10,8,0,0,4,3,0,0,9,2] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step314458 : Forces 13 101 13 [1,5,0,8,10,0,4,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314459 : Forces 13 101 13 [1,5,12,8,10,0,4,3,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step314460 : Forces 13 101 13 [1,5,0,8,10,12,4,3,0,0,9,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step314461 : Forces 13 101 13 [1,5,0,8,10,0,4,3,12,0,9,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step384865 : Forces 13 101 14 [1,5,0,8,10,0,4,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384866 : Forces 13 101 14 [1,5,13,8,10,0,4,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step384867 : Forces 13 101 14 [1,5,0,8,10,13,4,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step384868 : Forces 13 101 14 [1,5,0,8,10,0,4,3,13,12,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step314462 : Forces 13 101 13 [1,5,0,8,10,0,4,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384866⟩, True.intro⟩, True.intro⟩, step384867⟩, True.intro⟩, True.intro⟩, step384868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221183 : Forces 13 101 12 [1,5,0,8,10,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314459⟩, True.intro⟩, True.intro⟩, step314460⟩, True.intro⟩, True.intro⟩, step314461⟩, step314462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143220 : Forces 13 101 11 [1,5,0,8,10,0,4,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step221183
  decide +kernel

theorem step314463 : Forces 13 101 13 [1,5,0,8,0,10,4,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step314464 : Forces 13 101 13 [1,5,12,8,0,10,4,3,0,0,9,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step314465 : Forces 13 101 13 [1,5,0,8,12,10,4,3,0,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x32a94940949c4a4c24418820c2),(1666,p 0x5294)] ?_
  decide +kernel

theorem step314466 : Forces 13 101 13 [1,5,0,8,0,10,4,3,12,0,9,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520628e294626414834518828c2),(517,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step384869 : Forces 13 101 14 [1,5,0,8,0,10,4,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384870 : Forces 13 101 14 [1,5,13,8,0,10,4,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step384871 : Forces 13 101 14 [1,5,0,8,13,10,4,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step384872 : Forces 13 101 14 [1,5,0,8,0,10,4,3,13,12,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step314467 : Forces 13 101 13 [1,5,0,8,0,10,4,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384870⟩, True.intro⟩, step384871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221184 : Forces 13 101 12 [1,5,0,8,0,10,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314464⟩, True.intro⟩, step314465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314466⟩, step314467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143221 : Forces 13 101 11 [1,5,0,8,0,10,4,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step221184
  decide +kernel

theorem step143222 : Forces 13 101 11 [1,5,0,8,0,0,4,3,10,0,9,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40c51caa641483c518828c2),(384,p 0x19314918a40c51c9a239482c518828c2),(385,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step314468 : Forces 13 101 13 [1,5,0,8,0,0,4,3,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314469 : Forces 13 101 13 [1,5,12,8,0,0,4,3,0,10,9,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step384873 : Forces 13 101 14 [1,5,0,8,12,0,4,3,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384874 : Forces 13 101 14 [1,5,13,8,12,0,4,3,0,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step384875 : Forces 13 101 14 [1,5,0,8,12,13,4,3,0,10,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384876 : Forces 13 101 14 [1,5,0,8,12,0,4,3,13,10,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step314470 : Forces 13 101 13 [1,5,0,8,12,0,4,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step384873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384874⟩, True.intro⟩, True.intro⟩, step384875⟩, True.intro⟩, True.intro⟩, step384876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314471 : Forces 13 101 13 [1,5,0,8,0,12,4,3,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step314472 : Forces 13 101 13 [1,5,0,8,0,0,4,3,12,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step221185 : Forces 13 101 12 [1,5,0,8,0,0,4,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step314468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314469⟩, True.intro⟩, step314470⟩, step314471⟩, True.intro⟩, True.intro⟩, step314472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143223 : Forces 13 101 11 [1,5,0,8,0,0,4,3,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step221185
  decide +kernel

theorem step82429 : Forces 13 101 10 [1,5,0,8,0,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step143218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143219⟩, True.intro⟩, step143220⟩, step143221⟩, True.intro⟩, True.intro⟩, step143222⟩, step143223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39550 : Forces 13 101 9 [1,5,0,8,0,0,4,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step82423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82424⟩, True.intro⟩, step82425⟩, step82426⟩, True.intro⟩, True.intro⟩, step82427⟩, step82428⟩, step82429⟩, True.intro⟩
  decide +kernel

end Pure13L101
