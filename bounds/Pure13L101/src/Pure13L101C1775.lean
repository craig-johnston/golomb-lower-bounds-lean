import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44360 : Forces 13 101 9 [2,1,0,5,0,7,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44361 : Forces 13 101 9 [2,1,8,5,0,7,0,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step44362 : Forces 13 101 9 [2,1,0,5,8,7,0,0,0,0,6,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91427 : Forces 13 101 10 [2,1,0,5,0,7,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91428 : Forces 13 101 10 [2,1,9,5,0,7,8,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91429 : Forces 13 101 10 [2,1,0,5,9,7,8,0,0,0,6,4] [] Required := by
  refine priced 10003 [(556,p 0x196592907128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(556,p 0xba64210)] ?_
  decide +kernel

theorem step236777 : Forces 13 101 12 [2,1,0,5,0,7,8,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236778 : Forces 13 101 12 [2,1,11,5,0,7,8,9,0,0,6,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step236779 : Forces 13 101 12 [2,1,0,5,11,7,8,9,0,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step332321 : Forces 13 101 13 [2,1,0,5,0,7,8,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332322 : Forces 13 101 13 [2,1,12,5,0,7,8,9,11,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step332323 : Forces 13 101 13 [2,1,0,5,12,7,8,9,11,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step395682 : Forces 13 101 14 [2,1,0,5,0,7,8,9,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395683 : Forces 13 101 14 [2,1,13,5,0,7,8,9,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step395684 : Forces 13 101 14 [2,1,0,5,13,7,8,9,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step332324 : Forces 13 101 13 [2,1,0,5,0,7,8,9,11,12,6,4] [] Required := by
  refine splitGap ?_ step395682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395683⟩, True.intro⟩, step395684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236780 : Forces 13 101 12 [2,1,0,5,0,7,8,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step332321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332322⟩, True.intro⟩, step332323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236781 : Forces 13 101 12 [2,1,0,5,0,7,8,9,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step154971 : Forces 13 101 11 [2,1,0,5,0,7,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step236777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236778⟩, True.intro⟩, step236779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236780⟩, step236781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91430 : Forces 13 101 10 [2,1,0,5,0,7,8,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154971
  decide +kernel

theorem step236782 : Forces 13 101 12 [2,1,0,5,0,7,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236783 : Forces 13 101 12 [2,1,11,5,0,7,8,0,9,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step332325 : Forces 13 101 13 [2,1,0,5,11,7,8,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332326 : Forces 13 101 13 [2,1,12,5,11,7,8,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332327 : Forces 13 101 13 [2,1,0,5,11,7,8,12,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step332328 : Forces 13 101 13 [2,1,0,5,11,7,8,0,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step236784 : Forces 13 101 12 [2,1,0,5,11,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332327⟩, True.intro⟩, step332328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332329 : Forces 13 101 13 [2,1,0,5,0,7,8,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332330 : Forces 13 101 13 [2,1,12,5,0,7,8,11,9,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step332331 : Forces 13 101 13 [2,1,0,5,12,7,8,11,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step332332 : Forces 13 101 13 [2,1,0,5,0,7,8,11,9,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step236785 : Forces 13 101 12 [2,1,0,5,0,7,8,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step332329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332330⟩, True.intro⟩, step332331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236786 : Forces 13 101 12 [2,1,0,5,0,7,8,0,9,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154972 : Forces 13 101 11 [2,1,0,5,0,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step236782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236783⟩, True.intro⟩, step236784⟩, True.intro⟩, True.intro⟩, step236785⟩, True.intro⟩, step236786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91431 : Forces 13 101 10 [2,1,0,5,0,7,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154972
  decide +kernel

theorem step91432 : Forces 13 101 10 [2,1,0,5,0,7,8,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44363 : Forces 13 101 9 [2,1,0,5,0,7,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step91427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91428⟩, True.intro⟩, step91429⟩, True.intro⟩, True.intro⟩, step91430⟩, step91431⟩, step91432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91433 : Forces 13 101 10 [2,1,0,5,0,7,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91434 : Forces 13 101 10 [2,1,9,5,0,7,0,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91435 : Forces 13 101 10 [2,1,0,5,9,7,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step236787 : Forces 13 101 12 [2,1,0,5,0,7,9,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236788 : Forces 13 101 12 [2,1,11,5,0,7,9,8,0,0,6,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step236789 : Forces 13 101 12 [2,1,0,5,11,7,9,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step332333 : Forces 13 101 13 [2,1,0,5,0,7,9,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332334 : Forces 13 101 13 [2,1,12,5,0,7,9,8,11,0,6,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step332335 : Forces 13 101 13 [2,1,0,5,12,7,9,8,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step395685 : Forces 13 101 14 [2,1,0,5,0,7,9,8,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395686 : Forces 13 101 14 [2,1,13,5,0,7,9,8,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step395687 : Forces 13 101 14 [2,1,0,5,13,7,9,8,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step332336 : Forces 13 101 13 [2,1,0,5,0,7,9,8,11,12,6,4] [] Required := by
  refine splitGap ?_ step395685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395686⟩, True.intro⟩, step395687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236790 : Forces 13 101 12 [2,1,0,5,0,7,9,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step332333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332334⟩, True.intro⟩, step332335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236791 : Forces 13 101 12 [2,1,0,5,0,7,9,8,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step154973 : Forces 13 101 11 [2,1,0,5,0,7,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step236787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236788⟩, True.intro⟩, step236789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236790⟩, step236791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91436 : Forces 13 101 10 [2,1,0,5,0,7,9,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154973
  decide +kernel

theorem step236792 : Forces 13 101 12 [2,1,0,5,0,7,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236793 : Forces 13 101 12 [2,1,11,5,0,7,0,8,9,0,6,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step236794 : Forces 13 101 12 [2,1,0,5,11,7,0,8,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step332337 : Forces 13 101 13 [2,1,0,5,0,7,11,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332338 : Forces 13 101 13 [2,1,12,5,0,7,11,8,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step332339 : Forces 13 101 13 [2,1,0,5,12,7,11,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step332340 : Forces 13 101 13 [2,1,0,5,0,7,11,8,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step236795 : Forces 13 101 12 [2,1,0,5,0,7,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step332337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332338⟩, True.intro⟩, step332339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236796 : Forces 13 101 12 [2,1,0,5,0,7,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step154974 : Forces 13 101 11 [2,1,0,5,0,7,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step236792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236793⟩, True.intro⟩, step236794⟩, True.intro⟩, step236795⟩, True.intro⟩, True.intro⟩, step236796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91437 : Forces 13 101 10 [2,1,0,5,0,7,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154974
  decide +kernel

theorem step236797 : Forces 13 101 12 [2,1,0,5,0,7,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236798 : Forces 13 101 12 [2,1,11,5,0,7,0,8,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step332341 : Forces 13 101 13 [2,1,0,5,11,7,0,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332342 : Forces 13 101 13 [2,1,12,5,11,7,0,8,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332343 : Forces 13 101 13 [2,1,0,5,11,7,12,8,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395688 : Forces 13 101 14 [2,1,0,5,11,7,0,8,12,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395689 : Forces 13 101 14 [2,1,13,5,11,7,0,8,12,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step395690 : Forces 13 101 14 [2,1,0,5,11,7,13,8,12,9,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step332344 : Forces 13 101 13 [2,1,0,5,11,7,0,8,12,9,6,4] [] Required := by
  refine splitGap ?_ step395688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236799 : Forces 13 101 12 [2,1,0,5,11,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332343⟩, True.intro⟩, step332344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236800 : Forces 13 101 12 [2,1,0,5,0,7,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step236801 : Forces 13 101 12 [2,1,0,5,0,7,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154975 : Forces 13 101 11 [2,1,0,5,0,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step236797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236798⟩, True.intro⟩, step236799⟩, True.intro⟩, step236800⟩, True.intro⟩, step236801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91438 : Forces 13 101 10 [2,1,0,5,0,7,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step154975
  decide +kernel

theorem step44364 : Forces 13 101 9 [2,1,0,5,0,7,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step91433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91434⟩, True.intro⟩, step91435⟩, True.intro⟩, step91436⟩, True.intro⟩, step91437⟩, step91438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91439 : Forces 13 101 10 [2,1,0,5,0,7,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91440 : Forces 13 101 10 [2,1,9,5,0,7,0,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91441 : Forces 13 101 10 [2,1,0,5,9,7,0,0,8,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step236802 : Forces 13 101 12 [2,1,0,5,0,7,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236803 : Forces 13 101 12 [2,1,11,5,0,7,9,0,8,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step236804 : Forces 13 101 12 [2,1,0,5,11,7,9,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step332345 : Forces 13 101 13 [2,1,0,5,0,7,9,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332346 : Forces 13 101 13 [2,1,12,5,0,7,9,11,8,0,6,4] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step332347 : Forces 13 101 13 [2,1,0,5,12,7,9,11,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step332348 : Forces 13 101 13 [2,1,0,5,0,7,9,11,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step236805 : Forces 13 101 12 [2,1,0,5,0,7,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step332345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332346⟩, True.intro⟩, step332347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236806 : Forces 13 101 12 [2,1,0,5,0,7,9,0,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154976 : Forces 13 101 11 [2,1,0,5,0,7,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step236802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236803⟩, True.intro⟩, step236804⟩, True.intro⟩, True.intro⟩, step236805⟩, True.intro⟩, step236806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91442 : Forces 13 101 10 [2,1,0,5,0,7,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154976
  decide +kernel

theorem step236807 : Forces 13 101 12 [2,1,0,5,0,7,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236808 : Forces 13 101 12 [2,1,11,5,0,7,0,9,8,0,6,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step236809 : Forces 13 101 12 [2,1,0,5,11,7,0,9,8,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step332349 : Forces 13 101 13 [2,1,0,5,0,7,11,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332350 : Forces 13 101 13 [2,1,12,5,0,7,11,9,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step332351 : Forces 13 101 13 [2,1,0,5,12,7,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step332352 : Forces 13 101 13 [2,1,0,5,0,7,11,9,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step236810 : Forces 13 101 12 [2,1,0,5,0,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step332349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332350⟩, True.intro⟩, step332351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236811 : Forces 13 101 12 [2,1,0,5,0,7,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step154977 : Forces 13 101 11 [2,1,0,5,0,7,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step236807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236808⟩, True.intro⟩, step236809⟩, True.intro⟩, step236810⟩, True.intro⟩, True.intro⟩, step236811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91443 : Forces 13 101 10 [2,1,0,5,0,7,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154977
  decide +kernel

theorem step91444 : Forces 13 101 10 [2,1,0,5,0,7,0,0,8,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44365 : Forces 13 101 9 [2,1,0,5,0,7,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step91439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91440⟩, True.intro⟩, step91441⟩, True.intro⟩, step91442⟩, step91443⟩, True.intro⟩, step91444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91445 : Forces 13 101 10 [2,1,0,5,0,7,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91446 : Forces 13 101 10 [2,1,9,5,0,7,0,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91447 : Forces 13 101 10 [2,1,0,5,9,7,0,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step236812 : Forces 13 101 12 [2,1,0,5,0,7,9,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step236813 : Forces 13 101 12 [2,1,11,5,0,7,9,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236814 : Forces 13 101 12 [2,1,0,5,11,7,9,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step332353 : Forces 13 101 13 [2,1,0,5,0,7,9,11,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332354 : Forces 13 101 13 [2,1,12,5,0,7,9,11,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step395691 : Forces 13 101 14 [2,1,0,5,12,7,9,11,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395692 : Forces 13 101 14 [2,1,13,5,12,7,9,11,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step395693 : Forces 13 101 14 [2,1,0,5,12,7,9,11,13,8,6,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step332355 : Forces 13 101 13 [2,1,0,5,12,7,9,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step395691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332356 : Forces 13 101 13 [2,1,0,5,0,7,9,11,12,8,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step236815 : Forces 13 101 12 [2,1,0,5,0,7,9,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step332353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332354⟩, True.intro⟩, step332355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236816 : Forces 13 101 12 [2,1,0,5,0,7,9,0,11,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154978 : Forces 13 101 11 [2,1,0,5,0,7,9,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step236812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236813⟩, True.intro⟩, step236814⟩, True.intro⟩, True.intro⟩, step236815⟩, step236816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91448 : Forces 13 101 10 [2,1,0,5,0,7,9,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154978
  decide +kernel

theorem step236817 : Forces 13 101 12 [2,1,0,5,0,7,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236818 : Forces 13 101 12 [2,1,11,5,0,7,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236819 : Forces 13 101 12 [2,1,0,5,11,7,0,9,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step236820 : Forces 13 101 12 [2,1,0,5,0,7,11,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step236821 : Forces 13 101 12 [2,1,0,5,0,7,0,9,11,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154979 : Forces 13 101 11 [2,1,0,5,0,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step236817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236818⟩, True.intro⟩, step236819⟩, True.intro⟩, step236820⟩, True.intro⟩, step236821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91449 : Forces 13 101 10 [2,1,0,5,0,7,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154979
  decide +kernel

theorem step91450 : Forces 13 101 10 [2,1,0,5,0,7,0,0,9,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44366 : Forces 13 101 9 [2,1,0,5,0,7,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step91445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91446⟩, True.intro⟩, step91447⟩, True.intro⟩, step91448⟩, step91449⟩, step91450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19739 : Forces 13 101 8 [2,1,0,5,0,7,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44361⟩, True.intro⟩, step44362⟩, True.intro⟩, step44363⟩, step44364⟩, step44365⟩, step44366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44367 : Forces 13 101 9 [2,1,0,5,0,0,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44368 : Forces 13 101 9 [2,1,8,5,0,0,7,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step44369 : Forces 13 101 9 [2,1,0,5,8,0,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step91451 : Forces 13 101 10 [2,1,0,5,0,8,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91452 : Forces 13 101 10 [2,1,9,5,0,8,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step236822 : Forces 13 101 12 [2,1,0,5,9,8,7,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236823 : Forces 13 101 12 [2,1,11,5,9,8,7,0,0,0,6,4] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step236824 : Forces 13 101 12 [2,1,0,5,9,8,7,11,0,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step236825 : Forces 13 101 12 [2,1,0,5,9,8,7,0,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a928389418420a2c518828c2),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step236826 : Forces 13 101 12 [2,1,0,5,9,8,7,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step154980 : Forces 13 101 11 [2,1,0,5,9,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step236822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236824⟩, step236825⟩, step236826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91453 : Forces 13 101 10 [2,1,0,5,9,8,7,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154980
  decide +kernel

theorem step236827 : Forces 13 101 12 [2,1,0,5,0,8,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236828 : Forces 13 101 12 [2,1,11,5,0,8,7,9,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step236829 : Forces 13 101 12 [2,1,0,5,11,8,7,9,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332357 : Forces 13 101 13 [2,1,0,5,0,8,7,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332358 : Forces 13 101 13 [2,1,12,5,0,8,7,9,11,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step332359 : Forces 13 101 13 [2,1,0,5,12,8,7,9,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step395694 : Forces 13 101 14 [2,1,0,5,0,8,7,9,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395695 : Forces 13 101 14 [2,1,13,5,0,8,7,9,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step395696 : Forces 13 101 14 [2,1,0,5,13,8,7,9,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step332360 : Forces 13 101 13 [2,1,0,5,0,8,7,9,11,12,6,4] [] Required := by
  refine splitGap ?_ step395694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395695⟩, True.intro⟩, step395696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236830 : Forces 13 101 12 [2,1,0,5,0,8,7,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step332357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332358⟩, True.intro⟩, step332359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332361 : Forces 13 101 13 [2,1,0,5,0,8,7,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332362 : Forces 13 101 13 [2,1,12,5,0,8,7,9,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step332363 : Forces 13 101 13 [2,1,0,5,12,8,7,9,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step332364 : Forces 13 101 13 [2,1,0,5,0,8,7,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236831 : Forces 13 101 12 [2,1,0,5,0,8,7,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step332361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332362⟩, True.intro⟩, step332363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154981 : Forces 13 101 11 [2,1,0,5,0,8,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step236827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236828⟩, True.intro⟩, step236829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236830⟩, step236831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91454 : Forces 13 101 10 [2,1,0,5,0,8,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154981
  decide +kernel

theorem step236832 : Forces 13 101 12 [2,1,0,5,0,8,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236833 : Forces 13 101 12 [2,1,11,5,0,8,7,0,9,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step332365 : Forces 13 101 13 [2,1,0,5,11,8,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332366 : Forces 13 101 13 [2,1,12,5,11,8,7,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332367 : Forces 13 101 13 [2,1,0,5,11,8,7,12,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step332368 : Forces 13 101 13 [2,1,0,5,11,8,7,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step236834 : Forces 13 101 12 [2,1,0,5,11,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332367⟩, True.intro⟩, step332368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332369 : Forces 13 101 13 [2,1,0,5,0,8,7,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332370 : Forces 13 101 13 [2,1,12,5,0,8,7,11,9,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step332371 : Forces 13 101 13 [2,1,0,5,12,8,7,11,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step332372 : Forces 13 101 13 [2,1,0,5,0,8,7,11,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step236835 : Forces 13 101 12 [2,1,0,5,0,8,7,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step332369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332370⟩, True.intro⟩, step332371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236836 : Forces 13 101 12 [2,1,0,5,0,8,7,0,9,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154982 : Forces 13 101 11 [2,1,0,5,0,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step236832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236833⟩, True.intro⟩, step236834⟩, True.intro⟩, True.intro⟩, step236835⟩, True.intro⟩, step236836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91455 : Forces 13 101 10 [2,1,0,5,0,8,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154982
  decide +kernel

theorem step91456 : Forces 13 101 10 [2,1,0,5,0,8,7,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step44370 : Forces 13 101 9 [2,1,0,5,0,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step91451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91452⟩, True.intro⟩, step91453⟩, True.intro⟩, True.intro⟩, step91454⟩, step91455⟩, step91456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91457 : Forces 13 101 10 [2,1,0,5,0,0,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91458 : Forces 13 101 10 [2,1,9,5,0,0,7,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91459 : Forces 13 101 10 [2,1,0,5,9,0,7,8,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step236837 : Forces 13 101 12 [2,1,0,5,0,9,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236838 : Forces 13 101 12 [2,1,11,5,0,9,7,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step236839 : Forces 13 101 12 [2,1,0,5,11,9,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step332373 : Forces 13 101 13 [2,1,0,5,0,9,7,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332374 : Forces 13 101 13 [2,1,12,5,0,9,7,8,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step332375 : Forces 13 101 13 [2,1,0,5,12,9,7,8,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step395697 : Forces 13 101 14 [2,1,0,5,0,9,7,8,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395698 : Forces 13 101 14 [2,1,13,5,0,9,7,8,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step395699 : Forces 13 101 14 [2,1,0,5,13,9,7,8,11,12,6,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step332376 : Forces 13 101 13 [2,1,0,5,0,9,7,8,11,12,6,4] [] Required := by
  refine splitGap ?_ step395697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395698⟩, True.intro⟩, step395699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236840 : Forces 13 101 12 [2,1,0,5,0,9,7,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step332373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332374⟩, True.intro⟩, step332375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332377 : Forces 13 101 13 [2,1,0,5,0,9,7,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332378 : Forces 13 101 13 [2,1,12,5,0,9,7,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step332379 : Forces 13 101 13 [2,1,0,5,12,9,7,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step395700 : Forces 13 101 14 [2,1,0,5,0,9,7,8,12,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395701 : Forces 13 101 14 [2,1,13,5,0,9,7,8,12,11,6,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step395702 : Forces 13 101 14 [2,1,0,5,13,9,7,8,12,11,6,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step332380 : Forces 13 101 13 [2,1,0,5,0,9,7,8,12,11,6,4] [] Required := by
  refine splitGap ?_ step395700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395701⟩, True.intro⟩, step395702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236841 : Forces 13 101 12 [2,1,0,5,0,9,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step332377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332378⟩, True.intro⟩, step332379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154983 : Forces 13 101 11 [2,1,0,5,0,9,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step236837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236838⟩, True.intro⟩, step236839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236840⟩, step236841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91460 : Forces 13 101 10 [2,1,0,5,0,9,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154983
  decide +kernel

theorem step236842 : Forces 13 101 12 [2,1,0,5,0,0,7,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step236843 : Forces 13 101 12 [2,1,11,5,0,0,7,8,9,0,6,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step236844 : Forces 13 101 12 [2,1,0,5,11,0,7,8,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332381 : Forces 13 101 13 [2,1,0,5,0,11,7,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332382 : Forces 13 101 13 [2,1,12,5,0,11,7,8,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step332383 : Forces 13 101 13 [2,1,0,5,12,11,7,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step332384 : Forces 13 101 13 [2,1,0,5,0,11,7,8,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step236845 : Forces 13 101 12 [2,1,0,5,0,11,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step332381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332382⟩, True.intro⟩, step332383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236846 : Forces 13 101 12 [2,1,0,5,0,0,7,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step154984 : Forces 13 101 11 [2,1,0,5,0,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step236842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236843⟩, True.intro⟩, step236844⟩, step236845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91461 : Forces 13 101 10 [2,1,0,5,0,0,7,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154984
  decide +kernel

theorem step91462 : Forces 13 101 10 [2,1,0,5,0,0,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44371 : Forces 13 101 9 [2,1,0,5,0,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step91457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91458⟩, True.intro⟩, step91459⟩, step91460⟩, True.intro⟩, True.intro⟩, step91461⟩, step91462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91463 : Forces 13 101 10 [2,1,0,5,0,0,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91464 : Forces 13 101 10 [2,1,9,5,0,0,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91465 : Forces 13 101 10 [2,1,0,5,9,0,7,0,8,0,6,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step236847 : Forces 13 101 12 [2,1,0,5,0,9,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236848 : Forces 13 101 12 [2,1,11,5,0,9,7,0,8,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step236849 : Forces 13 101 12 [2,1,0,5,11,9,7,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step332385 : Forces 13 101 13 [2,1,0,5,0,9,7,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332386 : Forces 13 101 13 [2,1,12,5,0,9,7,11,8,0,6,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step332387 : Forces 13 101 13 [2,1,0,5,12,9,7,11,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332388 : Forces 13 101 13 [2,1,0,5,0,9,7,11,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step236850 : Forces 13 101 12 [2,1,0,5,0,9,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step332385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332386⟩, True.intro⟩, step332387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236851 : Forces 13 101 12 [2,1,0,5,0,9,7,0,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154985 : Forces 13 101 11 [2,1,0,5,0,9,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step236847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236848⟩, True.intro⟩, step236849⟩, True.intro⟩, True.intro⟩, step236850⟩, True.intro⟩, step236851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91466 : Forces 13 101 10 [2,1,0,5,0,9,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154985
  decide +kernel

theorem step236852 : Forces 13 101 12 [2,1,0,5,0,0,7,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step236853 : Forces 13 101 12 [2,1,11,5,0,0,7,9,8,0,6,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step236854 : Forces 13 101 12 [2,1,0,5,11,0,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332389 : Forces 13 101 13 [2,1,0,5,0,11,7,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332390 : Forces 13 101 13 [2,1,12,5,0,11,7,9,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step332391 : Forces 13 101 13 [2,1,0,5,12,11,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step332392 : Forces 13 101 13 [2,1,0,5,0,11,7,9,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step236855 : Forces 13 101 12 [2,1,0,5,0,11,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step332389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332390⟩, True.intro⟩, step332391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236856 : Forces 13 101 12 [2,1,0,5,0,0,7,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step154986 : Forces 13 101 11 [2,1,0,5,0,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step236852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236853⟩, True.intro⟩, step236854⟩, step236855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91467 : Forces 13 101 10 [2,1,0,5,0,0,7,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step154986
  decide +kernel

theorem step91468 : Forces 13 101 10 [2,1,0,5,0,0,7,0,8,9,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44372 : Forces 13 101 9 [2,1,0,5,0,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step91463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91464⟩, True.intro⟩, step91465⟩, step91466⟩, True.intro⟩, step91467⟩, True.intro⟩, step91468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91469 : Forces 13 101 10 [2,1,0,5,0,0,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91470 : Forces 13 101 10 [2,1,9,5,0,0,7,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91471 : Forces 13 101 10 [2,1,0,5,9,0,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step236857 : Forces 13 101 12 [2,1,0,5,0,9,7,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step236858 : Forces 13 101 12 [2,1,11,5,0,9,7,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236859 : Forces 13 101 12 [2,1,0,5,11,9,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step236860 : Forces 13 101 12 [2,1,0,5,0,9,7,11,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step236861 : Forces 13 101 12 [2,1,0,5,0,9,7,0,11,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154987 : Forces 13 101 11 [2,1,0,5,0,9,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step236857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236858⟩, True.intro⟩, step236859⟩, True.intro⟩, True.intro⟩, step236860⟩, step236861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91472 : Forces 13 101 10 [2,1,0,5,0,9,7,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154987
  decide +kernel

theorem step236862 : Forces 13 101 12 [2,1,0,5,0,0,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236863 : Forces 13 101 12 [2,1,11,5,0,0,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236864 : Forces 13 101 12 [2,1,0,5,11,0,7,9,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step236865 : Forces 13 101 12 [2,1,0,5,0,11,7,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step236866 : Forces 13 101 12 [2,1,0,5,0,0,7,9,11,8,6,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step154988 : Forces 13 101 11 [2,1,0,5,0,0,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step236862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236863⟩, True.intro⟩, step236864⟩, step236865⟩, True.intro⟩, True.intro⟩, step236866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91473 : Forces 13 101 10 [2,1,0,5,0,0,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step154988
  decide +kernel

theorem step91474 : Forces 13 101 10 [2,1,0,5,0,0,7,0,9,8,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44373 : Forces 13 101 9 [2,1,0,5,0,0,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step91469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91470⟩, True.intro⟩, step91471⟩, step91472⟩, True.intro⟩, step91473⟩, step91474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19740 : Forces 13 101 8 [2,1,0,5,0,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44368⟩, True.intro⟩, step44369⟩, step44370⟩, True.intro⟩, step44371⟩, step44372⟩, step44373⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
