import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21358 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step21359 : Forces 14 118 10 [1,7,6,9,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0xdb6a9494154d11ca40c51852882942),(667,p 0x36daa52504d13462902946),(111,p 0x36aaa4a504d13452902946),(111,p 0x94a4318c)] ?_
  decide +kernel

theorem step39896 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step39897 : Forces 14 118 11 [1,7,6,10,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step76425 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76426 : Forces 14 118 12 [1,7,6,11,9,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76427 : Forces 14 118 12 [1,7,6,0,9,10,11,4,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x6554c94a02108),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step124349 : Forces 14 118 13 [1,7,6,0,9,10,0,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124350 : Forces 14 118 13 [1,7,6,12,9,10,0,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step124351 : Forces 14 118 13 [1,7,6,0,9,10,12,4,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d52949162106),(3334,p 0x5294)] ?_
  decide +kernel

theorem step184349 : Forces 14 118 17 [1,7,6,0,9,10,0,4,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step186184 : Forces 14 118 18 [1,7,6,16,9,10,0,4,11,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186185 : Forces 14 118 18 [1,7,6,16,9,10,17,4,11,12,0,3,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step186186 : Forces 14 118 18 [1,7,6,16,9,10,0,4,11,12,17,3,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step184350 : Forces 14 118 17 [1,7,6,16,9,10,0,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step186184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186187 : Forces 14 118 18 [1,7,6,0,9,10,16,4,11,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186188 : Forces 14 118 18 [1,7,6,17,9,10,16,4,11,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step186189 : Forces 14 118 18 [1,7,6,0,9,10,16,4,11,12,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184351 : Forces 14 118 17 [1,7,6,0,9,10,16,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step186187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184352 : Forces 14 118 17 [1,7,6,0,9,10,0,4,11,12,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step179848 : Forces 14 118 16 [1,7,6,0,9,10,0,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step184349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184350⟩, True.intro⟩, True.intro⟩, step184351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171752 : Forces 14 118 15 [1,7,6,0,9,10,0,4,11,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step179848
  decide +kernel

theorem step156500 : Forces 14 118 14 [1,7,6,0,9,10,0,4,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171752
  decide +kernel

theorem step124352 : Forces 14 118 13 [1,7,6,0,9,10,0,4,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156500
  decide +kernel

theorem step124353 : Forces 14 118 13 [1,7,6,0,9,10,0,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76428 : Forces 14 118 12 [1,7,6,0,9,10,0,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124350⟩, True.intro⟩, True.intro⟩, step124351⟩, True.intro⟩, True.intro⟩, step124352⟩, step124353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124354 : Forces 14 118 13 [1,7,6,0,9,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124355 : Forces 14 118 13 [1,7,6,12,9,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179849 : Forces 14 118 16 [1,7,6,0,9,10,12,4,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179850 : Forces 14 118 16 [1,7,6,15,9,10,12,4,0,11,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step179851 : Forces 14 118 16 [1,7,6,0,9,10,12,4,15,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step179852 : Forces 14 118 16 [1,7,6,0,9,10,12,4,0,11,15,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171753 : Forces 14 118 15 [1,7,6,0,9,10,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step179849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179851⟩, True.intro⟩, step179852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156501 : Forces 14 118 14 [1,7,6,0,9,10,12,4,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171753
  decide +kernel

theorem step124356 : Forces 14 118 13 [1,7,6,0,9,10,12,4,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156501
  decide +kernel

theorem step179853 : Forces 14 118 16 [1,7,6,0,9,10,0,4,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179854 : Forces 14 118 16 [1,7,6,15,9,10,0,4,12,11,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x1b356a1ab48d5a0a92730939439c8),(555,p 0x366ad44c839841ca)] ?_
  decide +kernel

theorem step179855 : Forces 14 118 16 [1,7,6,0,9,10,15,4,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step179856 : Forces 14 118 16 [1,7,6,0,9,10,0,4,12,11,15,3,2] [] Required := by
  refine priced 11 [(1,p 0xa92730839468c41852082902),(1,p 0x839c2108)] ?_
  decide +kernel

theorem step171754 : Forces 14 118 15 [1,7,6,0,9,10,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step179853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179854⟩, True.intro⟩, True.intro⟩, step179855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156502 : Forces 14 118 14 [1,7,6,0,9,10,0,4,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171754
  decide +kernel

theorem step124357 : Forces 14 118 13 [1,7,6,0,9,10,0,4,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156502
  decide +kernel

theorem step124358 : Forces 14 118 13 [1,7,6,0,9,10,0,4,0,11,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step76429 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124355⟩, True.intro⟩, True.intro⟩, step124356⟩, True.intro⟩, step124357⟩, True.intro⟩, step124358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76430 : Forces 14 118 12 [1,7,6,0,9,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39898 : Forces 14 118 11 [1,7,6,0,9,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76426⟩, True.intro⟩, True.intro⟩, step76427⟩, True.intro⟩, step76428⟩, step76429⟩, step76430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39899 : Forces 14 118 11 [1,7,6,0,9,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step39900 : Forces 14 118 11 [1,7,6,0,9,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step76431 : Forces 14 118 12 [1,7,6,0,9,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76432 : Forces 14 118 12 [1,7,6,11,9,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124359 : Forces 14 118 13 [1,7,6,0,9,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124360 : Forces 14 118 13 [1,7,6,12,9,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179857 : Forces 14 118 16 [1,7,6,0,9,11,12,4,0,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179858 : Forces 14 118 16 [1,7,6,15,9,11,12,4,0,10,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step186190 : Forces 14 118 18 [1,7,6,0,9,11,12,4,15,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186191 : Forces 14 118 18 [1,7,6,17,9,11,12,4,15,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step186192 : Forces 14 118 18 [1,7,6,0,9,11,12,4,15,10,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184353 : Forces 14 118 17 [1,7,6,0,9,11,12,4,15,10,0,3,2] [] Required := by
  refine splitGap ?_ step186190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179859 : Forces 14 118 16 [1,7,6,0,9,11,12,4,15,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184353
  decide +kernel

theorem step179860 : Forces 14 118 16 [1,7,6,0,9,11,12,4,0,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step171755 : Forces 14 118 15 [1,7,6,0,9,11,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step179857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179859⟩, True.intro⟩, step179860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156503 : Forces 14 118 14 [1,7,6,0,9,11,12,4,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171755
  decide +kernel

theorem step124361 : Forces 14 118 13 [1,7,6,0,9,11,12,4,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156503
  decide +kernel

theorem step179861 : Forces 14 118 16 [1,7,6,0,9,11,0,4,12,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step186193 : Forces 14 118 18 [1,7,6,15,9,11,0,4,12,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186194 : Forces 14 118 18 [1,7,6,15,9,11,17,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step186195 : Forces 14 118 18 [1,7,6,15,9,11,0,4,12,10,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step184354 : Forces 14 118 17 [1,7,6,15,9,11,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step186193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179862 : Forces 14 118 16 [1,7,6,15,9,11,0,4,12,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184354
  decide +kernel

theorem step179863 : Forces 14 118 16 [1,7,6,0,9,11,15,4,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step179864 : Forces 14 118 16 [1,7,6,0,9,11,0,4,12,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step171756 : Forces 14 118 15 [1,7,6,0,9,11,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step179861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179862⟩, True.intro⟩, True.intro⟩, step179863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156504 : Forces 14 118 14 [1,7,6,0,9,11,0,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171756
  decide +kernel

theorem step124362 : Forces 14 118 13 [1,7,6,0,9,11,0,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156504
  decide +kernel

theorem step124363 : Forces 14 118 13 [1,7,6,0,9,11,0,4,0,10,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step76433 : Forces 14 118 12 [1,7,6,0,9,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124360⟩, True.intro⟩, True.intro⟩, step124361⟩, True.intro⟩, step124362⟩, True.intro⟩, step124363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76434 : Forces 14 118 12 [1,7,6,0,9,0,11,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step76435 : Forces 14 118 12 [1,7,6,0,9,0,0,4,11,10,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab4154c831468c41852082902),(1667,p 0x3c63182108),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step76436 : Forces 14 118 12 [1,7,6,0,9,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39901 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76432⟩, True.intro⟩, step76433⟩, step76434⟩, True.intro⟩, step76435⟩, True.intro⟩, step76436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39902 : Forces 14 118 11 [1,7,6,0,9,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21360 : Forces 14 118 10 [1,7,6,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39897⟩, True.intro⟩, step39898⟩, step39899⟩, True.intro⟩, step39900⟩, step39901⟩, step39902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39903 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step39904 : Forces 14 118 11 [1,7,6,10,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step76437 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76438 : Forces 14 118 12 [1,7,6,11,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76439 : Forces 14 118 12 [1,7,6,0,10,9,11,4,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x6554c94a02108),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step124364 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124365 : Forces 14 118 13 [1,7,6,12,10,9,0,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step124366 : Forces 14 118 13 [1,7,6,0,10,9,12,4,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d52949162106),(3334,p 0x5294)] ?_
  decide +kernel

theorem step184355 : Forces 14 118 17 [1,7,6,0,10,9,0,4,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step186196 : Forces 14 118 18 [1,7,6,16,10,9,0,4,11,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186197 : Forces 14 118 18 [1,7,6,16,10,9,17,4,11,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step186198 : Forces 14 118 18 [1,7,6,16,10,9,0,4,11,12,17,3,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step184356 : Forces 14 118 17 [1,7,6,16,10,9,0,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step186196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186199 : Forces 14 118 18 [1,7,6,0,10,9,16,4,11,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186200 : Forces 14 118 18 [1,7,6,17,10,9,16,4,11,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step186201 : Forces 14 118 18 [1,7,6,0,10,9,16,4,11,12,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step184357 : Forces 14 118 17 [1,7,6,0,10,9,16,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step186199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184358 : Forces 14 118 17 [1,7,6,0,10,9,0,4,11,12,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step179865 : Forces 14 118 16 [1,7,6,0,10,9,0,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step184355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184356⟩, True.intro⟩, True.intro⟩, step184357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171757 : Forces 14 118 15 [1,7,6,0,10,9,0,4,11,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step179865
  decide +kernel

theorem step156505 : Forces 14 118 14 [1,7,6,0,10,9,0,4,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171757
  decide +kernel

theorem step124367 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156505
  decide +kernel

theorem step124368 : Forces 14 118 13 [1,7,6,0,10,9,0,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76440 : Forces 14 118 12 [1,7,6,0,10,9,0,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124365⟩, True.intro⟩, True.intro⟩, step124366⟩, True.intro⟩, True.intro⟩, step124367⟩, step124368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124369 : Forces 14 118 13 [1,7,6,0,10,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124370 : Forces 14 118 13 [1,7,6,12,10,9,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179866 : Forces 14 118 16 [1,7,6,0,10,9,12,4,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179867 : Forces 14 118 16 [1,7,6,15,10,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step179868 : Forces 14 118 16 [1,7,6,0,10,9,12,4,15,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179869 : Forces 14 118 16 [1,7,6,0,10,9,12,4,0,11,15,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171758 : Forces 14 118 15 [1,7,6,0,10,9,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step179866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179868⟩, True.intro⟩, step179869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156506 : Forces 14 118 14 [1,7,6,0,10,9,12,4,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171758
  decide +kernel

theorem step124371 : Forces 14 118 13 [1,7,6,0,10,9,12,4,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156506
  decide +kernel

theorem step179870 : Forces 14 118 16 [1,7,6,0,10,9,0,4,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step186202 : Forces 14 118 18 [1,7,6,15,10,9,0,4,12,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186203 : Forces 14 118 18 [1,7,6,15,10,9,17,4,12,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step186204 : Forces 14 118 18 [1,7,6,15,10,9,0,4,12,11,17,3,2] [] Required := by
  refine collision 2 5 9 12 31 ?_
  decide +kernel

theorem step184359 : Forces 14 118 17 [1,7,6,15,10,9,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step186202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179871 : Forces 14 118 16 [1,7,6,15,10,9,0,4,12,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184359
  decide +kernel

theorem step179872 : Forces 14 118 16 [1,7,6,0,10,9,15,4,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step179873 : Forces 14 118 16 [1,7,6,0,10,9,0,4,12,11,15,3,2] [] Required := by
  refine priced 11 [(1,p 0xa92730839468c41852082902),(1,p 0x839c2108)] ?_
  decide +kernel

theorem step171759 : Forces 14 118 15 [1,7,6,0,10,9,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step179870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179871⟩, True.intro⟩, True.intro⟩, step179872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156507 : Forces 14 118 14 [1,7,6,0,10,9,0,4,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171759
  decide +kernel

theorem step124372 : Forces 14 118 13 [1,7,6,0,10,9,0,4,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156507
  decide +kernel

theorem step124373 : Forces 14 118 13 [1,7,6,0,10,9,0,4,0,11,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step76441 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124370⟩, True.intro⟩, True.intro⟩, step124371⟩, True.intro⟩, step124372⟩, True.intro⟩, step124373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76442 : Forces 14 118 12 [1,7,6,0,10,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39905 : Forces 14 118 11 [1,7,6,0,10,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76438⟩, True.intro⟩, True.intro⟩, step76439⟩, True.intro⟩, step76440⟩, step76441⟩, step76442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39906 : Forces 14 118 11 [1,7,6,0,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step39907 : Forces 14 118 11 [1,7,6,0,0,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step76443 : Forces 14 118 12 [1,7,6,0,0,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76444 : Forces 14 118 12 [1,7,6,11,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124374 : Forces 14 118 13 [1,7,6,0,11,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124375 : Forces 14 118 13 [1,7,6,12,11,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179874 : Forces 14 118 16 [1,7,6,0,11,9,12,4,0,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179875 : Forces 14 118 16 [1,7,6,15,11,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step179876 : Forces 14 118 16 [1,7,6,0,11,9,12,4,15,10,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step179877 : Forces 14 118 16 [1,7,6,0,11,9,12,4,0,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step171760 : Forces 14 118 15 [1,7,6,0,11,9,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step179874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179876⟩, True.intro⟩, step179877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156508 : Forces 14 118 14 [1,7,6,0,11,9,12,4,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171760
  decide +kernel

theorem step124376 : Forces 14 118 13 [1,7,6,0,11,9,12,4,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156508
  decide +kernel

theorem step179878 : Forces 14 118 16 [1,7,6,0,11,9,0,4,12,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179879 : Forces 14 118 16 [1,7,6,15,11,9,0,4,12,10,0,3,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step186205 : Forces 14 118 18 [1,7,6,0,11,9,15,4,12,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186206 : Forces 14 118 18 [1,7,6,17,11,9,15,4,12,10,0,3,2] [] Required := by
  refine collision 1 5 6 10 41 ?_
  decide +kernel

theorem step186207 : Forces 14 118 18 [1,7,6,0,11,9,15,4,12,10,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step184360 : Forces 14 118 17 [1,7,6,0,11,9,15,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step186205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179880 : Forces 14 118 16 [1,7,6,0,11,9,15,4,12,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184360
  decide +kernel

theorem step179881 : Forces 14 118 16 [1,7,6,0,11,9,0,4,12,10,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step171761 : Forces 14 118 15 [1,7,6,0,11,9,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step179878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179879⟩, True.intro⟩, True.intro⟩, step179880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156509 : Forces 14 118 14 [1,7,6,0,11,9,0,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171761
  decide +kernel

theorem step124377 : Forces 14 118 13 [1,7,6,0,11,9,0,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156509
  decide +kernel

theorem step124378 : Forces 14 118 13 [1,7,6,0,11,9,0,4,0,10,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step76445 : Forces 14 118 12 [1,7,6,0,11,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124375⟩, True.intro⟩, True.intro⟩, step124376⟩, True.intro⟩, step124377⟩, True.intro⟩, step124378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76446 : Forces 14 118 12 [1,7,6,0,0,9,11,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e25262268a41842082102),(555,p 0x1b356a2a525025272258a41842082102),(556,p 0x1b356a2a525025271e58841842082102),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step124379 : Forces 14 118 13 [1,7,6,0,0,9,0,4,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step124380 : Forces 14 118 13 [1,7,6,12,0,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step124381 : Forces 14 118 13 [1,7,6,0,12,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step124382 : Forces 14 118 13 [1,7,6,0,0,9,12,4,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step124383 : Forces 14 118 13 [1,7,6,0,0,9,0,4,11,10,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76447 : Forces 14 118 12 [1,7,6,0,0,9,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step124379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124380⟩, step124381⟩, True.intro⟩, step124382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76448 : Forces 14 118 12 [1,7,6,0,0,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39908 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76444⟩, step76445⟩, True.intro⟩, step76446⟩, True.intro⟩, step76447⟩, True.intro⟩, step76448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39909 : Forces 14 118 11 [1,7,6,0,0,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21361 : Forces 14 118 10 [1,7,6,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39904⟩, step39905⟩, True.intro⟩, step39906⟩, True.intro⟩, step39907⟩, step39908⟩, step39909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21362 : Forces 14 118 10 [1,7,6,0,0,0,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step21363 : Forces 14 118 10 [1,7,6,0,0,0,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step39910 : Forces 14 118 11 [1,7,6,0,0,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step39911 : Forces 14 118 11 [1,7,6,10,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step76449 : Forces 14 118 12 [1,7,6,0,10,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76450 : Forces 14 118 12 [1,7,6,11,10,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124384 : Forces 14 118 13 [1,7,6,0,10,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124385 : Forces 14 118 13 [1,7,6,12,10,11,0,4,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179882 : Forces 14 118 16 [1,7,6,0,10,11,12,4,0,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179883 : Forces 14 118 16 [1,7,6,15,10,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186208 : Forces 14 118 18 [1,7,6,0,10,11,12,4,15,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186209 : Forces 14 118 18 [1,7,6,17,10,11,12,4,15,9,0,3,2] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step186210 : Forces 14 118 18 [1,7,6,0,10,11,12,4,15,9,17,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step184361 : Forces 14 118 17 [1,7,6,0,10,11,12,4,15,9,0,3,2] [] Required := by
  refine splitGap ?_ step186208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179884 : Forces 14 118 16 [1,7,6,0,10,11,12,4,15,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184361
  decide +kernel

theorem step179885 : Forces 14 118 16 [1,7,6,0,10,11,12,4,0,9,15,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step171762 : Forces 14 118 15 [1,7,6,0,10,11,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step179882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179884⟩, True.intro⟩, step179885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156510 : Forces 14 118 14 [1,7,6,0,10,11,12,4,0,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171762
  decide +kernel

theorem step124386 : Forces 14 118 13 [1,7,6,0,10,11,12,4,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156510
  decide +kernel

theorem step124387 : Forces 14 118 13 [1,7,6,0,10,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step124388 : Forces 14 118 13 [1,7,6,0,10,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step76451 : Forces 14 118 12 [1,7,6,0,10,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124385⟩, True.intro⟩, True.intro⟩, step124386⟩, True.intro⟩, step124387⟩, True.intro⟩, step124388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76452 : Forces 14 118 12 [1,7,6,0,10,0,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step76453 : Forces 14 118 12 [1,7,6,0,10,0,0,4,11,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab4154c831468c41852082902),(1667,p 0x3c63182108),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step76454 : Forces 14 118 12 [1,7,6,0,10,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39912 : Forces 14 118 11 [1,7,6,0,10,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76450⟩, True.intro⟩, step76451⟩, step76452⟩, True.intro⟩, step76453⟩, True.intro⟩, step76454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76455 : Forces 14 118 12 [1,7,6,0,0,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76456 : Forces 14 118 12 [1,7,6,11,0,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124389 : Forces 14 118 13 [1,7,6,0,11,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124390 : Forces 14 118 13 [1,7,6,12,11,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step179886 : Forces 14 118 16 [1,7,6,0,11,10,12,4,0,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179887 : Forces 14 118 16 [1,7,6,15,11,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step186211 : Forces 14 118 18 [1,7,6,0,11,10,12,4,15,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186212 : Forces 14 118 18 [1,7,6,17,11,10,12,4,15,9,0,3,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step186213 : Forces 14 118 18 [1,7,6,0,11,10,12,4,15,9,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step184362 : Forces 14 118 17 [1,7,6,0,11,10,12,4,15,9,0,3,2] [] Required := by
  refine splitGap ?_ step186211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179888 : Forces 14 118 16 [1,7,6,0,11,10,12,4,15,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184362
  decide +kernel

theorem step179889 : Forces 14 118 16 [1,7,6,0,11,10,12,4,0,9,15,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c58841842082102)] ?_
  decide +kernel

theorem step171763 : Forces 14 118 15 [1,7,6,0,11,10,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step179886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179888⟩, True.intro⟩, step179889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156511 : Forces 14 118 14 [1,7,6,0,11,10,12,4,0,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step171763
  decide +kernel

theorem step124391 : Forces 14 118 13 [1,7,6,0,11,10,12,4,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step156511
  decide +kernel

theorem step124392 : Forces 14 118 13 [1,7,6,0,11,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step124393 : Forces 14 118 13 [1,7,6,0,11,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step76457 : Forces 14 118 12 [1,7,6,0,11,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124390⟩, True.intro⟩, True.intro⟩, step124391⟩, True.intro⟩, step124392⟩, True.intro⟩, step124393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76458 : Forces 14 118 12 [1,7,6,0,0,10,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e25262268a41842082102),(555,p 0x1b356a2a525025272258a41842082102),(556,p 0x1b356a2a525025271e58841842082102),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step76459 : Forces 14 118 12 [1,7,6,0,0,10,0,4,11,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab41528e62268c41852082902),(1667,p 0x1ce7162108)] ?_
  decide +kernel

theorem step76460 : Forces 14 118 12 [1,7,6,0,0,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step39913 : Forces 14 118 11 [1,7,6,0,0,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76456⟩, step76457⟩, True.intro⟩, step76458⟩, True.intro⟩, step76459⟩, True.intro⟩, step76460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39914 : Forces 14 118 11 [1,7,6,0,0,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step39915 : Forces 14 118 11 [1,7,6,0,0,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step39916 : Forces 14 118 11 [1,7,6,0,0,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step21364 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39911⟩, step39912⟩, step39913⟩, step39914⟩, True.intro⟩, step39915⟩, True.intro⟩, step39916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21365 : Forces 14 118 10 [1,7,6,0,0,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step11420 : Forces 14 118 9 [1,7,6,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21359⟩, step21360⟩, step21361⟩, step21362⟩, True.intro⟩, step21363⟩, step21364⟩, step21365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4830 : Forces 14 118 8 [1,7,6,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11420
  decide +kernel

theorem step4831 : Forces 14 118 8 [1,0,6,7,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(318,p 0x1b6db35282aaa641481ca31a3082),(19,p 0x1b6d529282689a314818a3162882),(805,p 0x1b6d529282689a314814a3122082),(94,p 0x1b55529282689a294814a3122082),(37,p 0x36aa64a5044f18a50e1882),(281,p 0x36aa64a5044d14a50e1882)] ?_
  decide +kernel

end Pure14L118
