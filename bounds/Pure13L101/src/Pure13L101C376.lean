import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58908 : Forces 13 101 10 [1,4,0,0,0,0,2,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step58909 : Forces 13 101 10 [1,4,9,0,0,0,2,6,0,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x5494a47962108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step178640 : Forces 13 101 12 [1,4,0,9,0,0,2,6,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178641 : Forces 13 101 12 [1,4,11,9,0,0,2,6,0,0,7,3] [] Required := by
  refine priced 4 [(1,p 0x32a92940949c89a2948)] ?_
  decide +kernel

theorem step266587 : Forces 13 101 13 [1,4,0,9,11,0,2,6,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356318 : Forces 13 101 14 [1,4,12,9,11,0,2,6,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356319 : Forces 13 101 14 [1,4,12,9,11,13,2,6,0,0,7,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step356320 : Forces 13 101 14 [1,4,12,9,11,0,2,6,13,0,7,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step356321 : Forces 13 101 14 [1,4,12,9,11,0,2,6,0,13,7,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step266588 : Forces 13 101 13 [1,4,12,9,11,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step356318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356319⟩, True.intro⟩, True.intro⟩, step356320⟩, step356321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266589 : Forces 13 101 13 [1,4,0,9,11,12,2,6,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step266590 : Forces 13 101 13 [1,4,0,9,11,0,2,6,12,0,7,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step356322 : Forces 13 101 14 [1,4,0,9,11,0,2,6,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356323 : Forces 13 101 14 [1,4,13,9,11,0,2,6,0,12,7,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step407526 : Forces 13 101 15 [1,4,0,9,11,13,2,6,0,12,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407527 : Forces 13 101 15 [1,4,14,9,11,13,2,6,0,12,7,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step407528 : Forces 13 101 15 [1,4,0,9,11,13,2,6,14,12,7,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step356324 : Forces 13 101 14 [1,4,0,9,11,13,2,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step407526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356325 : Forces 13 101 14 [1,4,0,9,11,0,2,6,13,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step266591 : Forces 13 101 13 [1,4,0,9,11,0,2,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step356322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356323⟩, True.intro⟩, True.intro⟩, step356324⟩, True.intro⟩, True.intro⟩, step356325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178642 : Forces 13 101 12 [1,4,0,9,11,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step266587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266588⟩, True.intro⟩, True.intro⟩, step266589⟩, True.intro⟩, True.intro⟩, step266590⟩, step266591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266592 : Forces 13 101 13 [1,4,0,9,0,11,2,6,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step266593 : Forces 13 101 13 [1,4,12,9,0,11,2,6,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xcaa4a5025271e2948),(1,p 0xca64a5025271e2948),(1,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step407529 : Forces 13 101 15 [1,4,0,9,12,11,2,6,0,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407530 : Forces 13 101 15 [1,4,14,9,12,11,2,6,0,0,7,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step407531 : Forces 13 101 15 [1,4,0,9,12,11,2,6,14,0,7,3] [] Required := by
  refine priced 10003 [(370,p 0x19314918a40c51c5a8c44718838c2),(371,p 0x19314918a40c51c528c3c518828c2)] ?_
  decide +kernel

theorem step407532 : Forces 13 101 15 [1,4,0,9,12,11,2,6,0,14,7,3] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step356326 : Forces 13 101 14 [1,4,0,9,12,11,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step407529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407531⟩, step407532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266594 : Forces 13 101 13 [1,4,0,9,12,11,2,6,0,0,7,3] [] Required := by
  refine advance 5 7 ?_ step356326
  decide +kernel

theorem step266595 : Forces 13 101 13 [1,4,0,9,0,11,2,6,12,0,7,3] [] Required := by
  refine priced 5000 [(263,p 0xc98a48c520628e29462641482c518828c2),(395,p 0x1929491e294824418820c2),(263,p 0x529418c6)] ?_
  decide +kernel

theorem step266596 : Forces 13 101 13 [1,4,0,9,0,11,2,6,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step178643 : Forces 13 101 12 [1,4,0,9,0,11,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step266592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266593⟩, True.intro⟩, step266594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266595⟩, step266596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178644 : Forces 13 101 12 [1,4,0,9,0,0,2,6,11,0,7,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c9a641482c518828c2),(192,p 0x19314918a40c51c9a241482c518828c2),(769,p 0x64a52489e294824418820c2),(192,p 0x529418c6)] ?_
  decide +kernel

theorem step266597 : Forces 13 101 13 [1,4,0,9,0,0,2,6,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266598 : Forces 13 101 13 [1,4,12,9,0,0,2,6,0,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step266599 : Forces 13 101 13 [1,4,0,9,12,0,2,6,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step356327 : Forces 13 101 14 [1,4,0,9,0,12,2,6,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356328 : Forces 13 101 14 [1,4,13,9,0,12,2,6,0,11,7,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step433637 : Forces 13 101 16 [1,4,0,9,13,12,2,6,0,11,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433638 : Forces 13 101 16 [1,4,15,9,13,12,2,6,0,11,7,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step433639 : Forces 13 101 16 [1,4,0,9,13,12,2,6,15,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step407533 : Forces 13 101 15 [1,4,0,9,13,12,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step433637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356329 : Forces 13 101 14 [1,4,0,9,13,12,2,6,0,11,7,3] [] Required := by
  refine advance 5 7 ?_ step407533
  decide +kernel

theorem step356330 : Forces 13 101 14 [1,4,0,9,0,12,2,6,13,11,7,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step266600 : Forces 13 101 13 [1,4,0,9,0,12,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step356327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356328⟩, True.intro⟩, step356329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266601 : Forces 13 101 13 [1,4,0,9,0,0,2,6,12,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step178645 : Forces 13 101 12 [1,4,0,9,0,0,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step266597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266598⟩, True.intro⟩, step266599⟩, step266600⟩, True.intro⟩, True.intro⟩, step266601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111317 : Forces 13 101 11 [1,4,0,9,0,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step178640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178641⟩, True.intro⟩, step178642⟩, step178643⟩, True.intro⟩, True.intro⟩, step178644⟩, step178645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58910 : Forces 13 101 10 [1,4,0,9,0,0,2,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111317
  decide +kernel

theorem step178646 : Forces 13 101 12 [1,4,0,0,9,0,2,6,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266602 : Forces 13 101 13 [1,4,11,0,9,0,2,6,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step356331 : Forces 13 101 14 [1,4,11,12,9,0,2,6,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356332 : Forces 13 101 14 [1,4,11,12,9,13,2,6,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step356333 : Forces 13 101 14 [1,4,11,12,9,0,2,6,13,0,7,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356334 : Forces 13 101 14 [1,4,11,12,9,0,2,6,0,13,7,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step266603 : Forces 13 101 13 [1,4,11,12,9,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step356331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356332⟩, True.intro⟩, True.intro⟩, step356333⟩, step356334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266604 : Forces 13 101 13 [1,4,11,0,9,12,2,6,0,0,7,3] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step356335 : Forces 13 101 14 [1,4,11,0,9,0,2,6,12,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407534 : Forces 13 101 15 [1,4,11,13,9,0,2,6,12,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407535 : Forces 13 101 15 [1,4,11,13,9,14,2,6,12,0,7,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step407536 : Forces 13 101 15 [1,4,11,13,9,0,2,6,12,14,7,3] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step356336 : Forces 13 101 14 [1,4,11,13,9,0,2,6,12,0,7,3] [] Required := by
  refine splitGap ?_ step407534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356337 : Forces 13 101 14 [1,4,11,0,9,13,2,6,12,0,7,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356338 : Forces 13 101 14 [1,4,11,0,9,0,2,6,12,13,7,3] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step266605 : Forces 13 101 13 [1,4,11,0,9,0,2,6,12,0,7,3] [] Required := by
  refine splitGap ?_ step356335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356336⟩, True.intro⟩, step356337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356339 : Forces 13 101 14 [1,4,11,0,9,0,2,6,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step356340 : Forces 13 101 14 [1,4,11,13,9,0,2,6,0,12,7,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step356341 : Forces 13 101 14 [1,4,11,0,9,13,2,6,0,12,7,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step356342 : Forces 13 101 14 [1,4,11,0,9,0,2,6,13,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step266606 : Forces 13 101 13 [1,4,11,0,9,0,2,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step356339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356340⟩, True.intro⟩, step356341⟩, True.intro⟩, True.intro⟩, step356342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178647 : Forces 13 101 12 [1,4,11,0,9,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step266602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266603⟩, True.intro⟩, step266604⟩, True.intro⟩, True.intro⟩, step266605⟩, step266606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266607 : Forces 13 101 13 [1,4,0,11,9,0,2,6,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356343 : Forces 13 101 14 [1,4,12,11,9,0,2,6,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356344 : Forces 13 101 14 [1,4,12,11,9,13,2,6,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step407537 : Forces 13 101 15 [1,4,12,11,9,0,2,6,13,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407538 : Forces 13 101 15 [1,4,12,11,9,14,2,6,13,0,7,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step407539 : Forces 13 101 15 [1,4,12,11,9,0,2,6,13,14,7,3] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step356345 : Forces 13 101 14 [1,4,12,11,9,0,2,6,13,0,7,3] [] Required := by
  refine splitGap ?_ step407537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356346 : Forces 13 101 14 [1,4,12,11,9,0,2,6,0,13,7,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step266608 : Forces 13 101 13 [1,4,12,11,9,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step356343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356344⟩, True.intro⟩, True.intro⟩, step356345⟩, step356346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266609 : Forces 13 101 13 [1,4,0,11,9,12,2,6,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step266610 : Forces 13 101 13 [1,4,0,11,9,0,2,6,12,0,7,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step356347 : Forces 13 101 14 [1,4,0,11,9,0,2,6,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407540 : Forces 13 101 15 [1,4,13,11,9,0,2,6,0,12,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407541 : Forces 13 101 15 [1,4,13,11,9,14,2,6,0,12,7,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407542 : Forces 13 101 15 [1,4,13,11,9,0,2,6,14,12,7,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step356348 : Forces 13 101 14 [1,4,13,11,9,0,2,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step407540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407541⟩, True.intro⟩, True.intro⟩, step407542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356349 : Forces 13 101 14 [1,4,0,11,9,13,2,6,0,12,7,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step356350 : Forces 13 101 14 [1,4,0,11,9,0,2,6,13,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step266611 : Forces 13 101 13 [1,4,0,11,9,0,2,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step356347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356348⟩, True.intro⟩, True.intro⟩, step356349⟩, True.intro⟩, True.intro⟩, step356350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178648 : Forces 13 101 12 [1,4,0,11,9,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step266607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266608⟩, True.intro⟩, True.intro⟩, step266609⟩, True.intro⟩, True.intro⟩, step266610⟩, step266611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178649 : Forces 13 101 12 [1,4,0,0,9,11,2,6,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step178650 : Forces 13 101 12 [1,4,0,0,9,0,2,6,11,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c99262912c518828c2),(769,p 0x294a0e63091c318818c2),(770,p 0x1218c6)] ?_
  decide +kernel

theorem step266612 : Forces 13 101 13 [1,4,0,0,9,0,2,6,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step356351 : Forces 13 101 14 [1,4,12,0,9,0,2,6,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407543 : Forces 13 101 15 [1,4,12,13,9,0,2,6,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407544 : Forces 13 101 15 [1,4,12,13,9,14,2,6,0,11,7,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step407545 : Forces 13 101 15 [1,4,12,13,9,0,2,6,14,11,7,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step356352 : Forces 13 101 14 [1,4,12,13,9,0,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step407543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407544⟩, True.intro⟩, True.intro⟩, step407545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356353 : Forces 13 101 14 [1,4,12,0,9,13,2,6,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356354 : Forces 13 101 14 [1,4,12,0,9,0,2,6,13,11,7,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step266613 : Forces 13 101 13 [1,4,12,0,9,0,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step356351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356352⟩, True.intro⟩, step356353⟩, True.intro⟩, True.intro⟩, step356354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266614 : Forces 13 101 13 [1,4,0,12,9,0,2,6,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step266615 : Forces 13 101 13 [1,4,0,0,9,12,2,6,0,11,7,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step266616 : Forces 13 101 13 [1,4,0,0,9,0,2,6,12,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step178651 : Forces 13 101 12 [1,4,0,0,9,0,2,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step266612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266613⟩, step266614⟩, True.intro⟩, step266615⟩, True.intro⟩, True.intro⟩, step266616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111318 : Forces 13 101 11 [1,4,0,0,9,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step178646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178647⟩, step178648⟩, True.intro⟩, step178649⟩, True.intro⟩, True.intro⟩, step178650⟩, step178651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58911 : Forces 13 101 10 [1,4,0,0,9,0,2,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111318
  decide +kernel

theorem step58912 : Forces 13 101 10 [1,4,0,0,0,9,2,6,0,0,7,3] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step58913 : Forces 13 101 10 [1,4,0,0,0,0,2,6,9,0,7,3] [] Required := by
  refine priced 9999 [(714,p 0x326292314818a3954d12c518828c2),(476,p 0x14a5112c91c318818c2),(239,p 0x52942c91c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step178652 : Forces 13 101 12 [1,4,0,0,0,0,2,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step178653 : Forces 13 101 12 [1,4,11,0,0,0,2,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step266617 : Forces 13 101 13 [1,4,0,11,0,0,2,6,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266618 : Forces 13 101 13 [1,4,12,11,0,0,2,6,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step356355 : Forces 13 101 14 [1,4,0,11,12,0,2,6,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407546 : Forces 13 101 15 [1,4,13,11,12,0,2,6,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407547 : Forces 13 101 15 [1,4,13,11,12,14,2,6,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407548 : Forces 13 101 15 [1,4,13,11,12,0,2,6,14,9,7,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step356356 : Forces 13 101 14 [1,4,13,11,12,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step407546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407547⟩, True.intro⟩, True.intro⟩, step407548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407549 : Forces 13 101 15 [1,4,0,11,12,13,2,6,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407550 : Forces 13 101 15 [1,4,14,11,12,13,2,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407551 : Forces 13 101 15 [1,4,0,11,12,13,2,6,14,9,7,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step356357 : Forces 13 101 14 [1,4,0,11,12,13,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step407549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356358 : Forces 13 101 14 [1,4,0,11,12,0,2,6,13,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step266619 : Forces 13 101 13 [1,4,0,11,12,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step356355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356356⟩, True.intro⟩, True.intro⟩, step356357⟩, True.intro⟩, True.intro⟩, step356358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356359 : Forces 13 101 14 [1,4,0,11,0,12,2,6,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356360 : Forces 13 101 14 [1,4,13,11,0,12,2,6,0,9,7,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step433640 : Forces 13 101 16 [1,4,0,11,13,12,2,6,0,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433641 : Forces 13 101 16 [1,4,15,11,13,12,2,6,0,9,7,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step433642 : Forces 13 101 16 [1,4,0,11,13,12,2,6,15,9,7,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step407552 : Forces 13 101 15 [1,4,0,11,13,12,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step433640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356361 : Forces 13 101 14 [1,4,0,11,13,12,2,6,0,9,7,3] [] Required := by
  refine advance 5 7 ?_ step407552
  decide +kernel

theorem step356362 : Forces 13 101 14 [1,4,0,11,0,12,2,6,13,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step266620 : Forces 13 101 13 [1,4,0,11,0,12,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step356359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356360⟩, True.intro⟩, step356361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266621 : Forces 13 101 13 [1,4,0,11,0,0,2,6,12,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step178654 : Forces 13 101 12 [1,4,0,11,0,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step266617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266618⟩, True.intro⟩, step266619⟩, step266620⟩, True.intro⟩, True.intro⟩, step266621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266622 : Forces 13 101 13 [1,4,0,0,11,0,2,6,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266623 : Forces 13 101 13 [1,4,12,0,11,0,2,6,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step356363 : Forces 13 101 14 [1,4,0,12,11,0,2,6,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407553 : Forces 13 101 15 [1,4,13,12,11,0,2,6,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407554 : Forces 13 101 15 [1,4,13,12,11,14,2,6,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407555 : Forces 13 101 15 [1,4,13,12,11,0,2,6,14,9,7,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step356364 : Forces 13 101 14 [1,4,13,12,11,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step407553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407554⟩, True.intro⟩, True.intro⟩, step407555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407556 : Forces 13 101 15 [1,4,0,12,11,13,2,6,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407557 : Forces 13 101 15 [1,4,14,12,11,13,2,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407558 : Forces 13 101 15 [1,4,0,12,11,13,2,6,14,9,7,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step356365 : Forces 13 101 14 [1,4,0,12,11,13,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step407556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356366 : Forces 13 101 14 [1,4,0,12,11,0,2,6,13,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step266624 : Forces 13 101 13 [1,4,0,12,11,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step356363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356364⟩, True.intro⟩, True.intro⟩, step356365⟩, True.intro⟩, True.intro⟩, step356366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266625 : Forces 13 101 13 [1,4,0,0,11,12,2,6,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x15252812938b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step266626 : Forces 13 101 13 [1,4,0,0,11,0,2,6,12,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178655 : Forces 13 101 12 [1,4,0,0,11,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step266622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266623⟩, step266624⟩, True.intro⟩, step266625⟩, True.intro⟩, True.intro⟩, step266626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178656 : Forces 13 101 12 [1,4,0,0,0,11,2,6,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step178657 : Forces 13 101 12 [1,4,0,0,0,0,2,6,11,9,7,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step111319 : Forces 13 101 11 [1,4,0,0,0,0,2,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step178652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178653⟩, step178654⟩, step178655⟩, step178656⟩, True.intro⟩, True.intro⟩, step178657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58914 : Forces 13 101 10 [1,4,0,0,0,0,2,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111319
  decide +kernel

theorem step27196 : Forces 13 101 9 [1,4,0,0,0,0,2,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step58908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58909⟩, step58910⟩, step58911⟩, step58912⟩, True.intro⟩, True.intro⟩, step58913⟩, step58914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12430 : Forces 13 101 8 [1,4,0,0,0,0,2,6,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step27196
  decide +kernel

theorem step12431 : Forces 13 101 8 [1,4,0,0,0,0,2,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27197 : Forces 13 101 9 [1,4,7,0,0,0,2,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step27198 : Forces 13 101 9 [1,4,7,8,0,0,2,0,6,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step58915 : Forces 13 101 10 [1,4,7,0,8,0,2,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step58916 : Forces 13 101 10 [1,4,7,9,8,0,2,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step58917 : Forces 13 101 10 [1,4,7,0,8,9,2,0,6,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step58918 : Forces 13 101 10 [1,4,7,0,8,0,2,9,6,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step58919 : Forces 13 101 10 [1,4,7,0,8,0,2,0,6,9,0,3] [] Required := by
  refine priced 10000 [(189,p 0x3262d431692a520e4c831478a41852082902),(1320,p 0x3262d431692a4a0e44731458a41842082102),(189,p 0x316b22420e3c63142108),(566,p 0xb5ac398c)] ?_
  decide +kernel

theorem step58920 : Forces 13 101 10 [1,4,7,0,8,0,2,0,6,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27199 : Forces 13 101 9 [1,4,7,0,8,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step58915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58916⟩, True.intro⟩, step58917⟩, True.intro⟩, step58918⟩, True.intro⟩, step58919⟩, step58920⟩, True.intro⟩
  decide +kernel

theorem step27200 : Forces 13 101 9 [1,4,7,0,0,8,2,0,6,0,0,3] [] Required := by
  refine priced 40 [(2,p 0x65931492a520e25062278a41852082902),(1,p 0x6593149264a0e25061e58841842082102),(1,p 0x6592d49264a0e25061e58841842082102),(1,p 0x6592d49264a0e21061e58841842082102),(1,p 0x6592949264a0e21061e58841842082102),(4,p 0x64a528294a)] ?_
  decide +kernel

theorem step27201 : Forces 13 101 9 [1,4,7,0,0,0,2,8,6,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x65529491e5922106)] ?_
  decide +kernel

theorem step27202 : Forces 13 101 9 [1,4,7,0,0,0,2,0,6,8,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254a41c89e58a41842082102),(1428,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step27203 : Forces 13 101 9 [1,4,7,0,0,0,2,0,6,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12432 : Forces 13 101 8 [1,4,7,0,0,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step27197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27198⟩, step27199⟩, step27200⟩, True.intro⟩, step27201⟩, True.intro⟩, step27202⟩, step27203⟩, True.intro⟩
  decide +kernel

theorem step12433 : Forces 13 101 8 [1,4,0,7,0,0,2,0,6,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step27204 : Forces 13 101 9 [1,4,0,0,7,0,2,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58921 : Forces 13 101 10 [1,4,8,0,7,0,2,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step58922 : Forces 13 101 10 [1,4,8,9,7,0,2,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step58923 : Forces 13 101 10 [1,4,8,0,7,9,2,0,6,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a499310716830a41488e41872083902),(217,p 0x32c98a495290712830941478e41852082902),(1087,p 0x325294),(652,p 0x2e5294)] ?_
  decide +kernel

theorem step58924 : Forces 13 101 10 [1,4,8,0,7,0,2,9,6,0,0,3] [] Required := by
  refine priced 10003 [(351,p 0x32c98a48c520628e4c931478a41852082902),(351,p 0x32c98a48a520528e4c931478a41852082902),(351,p 0x32c98a48a520528e4c831458a41852082902),(175,p 0x3252943c63142108)] ?_
  decide +kernel

theorem step111320 : Forces 13 101 11 [1,4,8,0,7,0,2,0,6,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111321 : Forces 13 101 11 [1,4,8,10,7,0,2,0,6,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step111322 : Forces 13 101 11 [1,4,8,0,7,10,2,0,6,9,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111323 : Forces 13 101 11 [1,4,8,0,7,0,2,10,6,9,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111324 : Forces 13 101 11 [1,4,8,0,7,0,2,0,6,9,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step58925 : Forces 13 101 10 [1,4,8,0,7,0,2,0,6,9,0,3] [] Required := by
  refine splitGap ?_ step111320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111321⟩, True.intro⟩, step111322⟩, True.intro⟩, step111323⟩, True.intro⟩, True.intro⟩, step111324⟩, True.intro⟩
  decide +kernel

theorem step58926 : Forces 13 101 10 [1,4,8,0,7,0,2,0,6,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27205 : Forces 13 101 9 [1,4,8,0,7,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step58921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58922⟩, True.intro⟩, step58923⟩, True.intro⟩, step58924⟩, True.intro⟩, step58925⟩, step58926⟩, True.intro⟩
  decide +kernel

theorem step27206 : Forces 13 101 9 [1,4,0,8,7,0,2,0,6,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step58927 : Forces 13 101 10 [1,4,0,0,7,8,2,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step58928 : Forces 13 101 10 [1,4,9,0,7,8,2,0,6,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a499310716830a41488e41872083902),(217,p 0x32c98a495290712830941478e41852082902),(1087,p 0x325294),(652,p 0x2e5294)] ?_
  decide +kernel

theorem step58929 : Forces 13 101 10 [1,4,0,9,7,8,2,0,6,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a499310716830a41442083c718838c2),(217,p 0x1964c524a9483894184a0a3c518828c2),(1087,p 0x64a52818c6),(652,p 0x2e5294)] ?_
  decide +kernel

theorem step58930 : Forces 13 101 10 [1,4,0,0,7,8,2,9,6,0,0,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step58931 : Forces 13 101 10 [1,4,0,0,7,8,2,0,6,9,0,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step178658 : Forces 13 101 12 [1,4,0,0,7,8,2,0,6,0,9,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step178659 : Forces 13 101 12 [1,4,11,0,7,8,2,0,6,0,9,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step178660 : Forces 13 101 12 [1,4,0,11,7,8,2,0,6,0,9,3] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step178661 : Forces 13 101 12 [1,4,0,0,7,8,2,11,6,0,9,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step178662 : Forces 13 101 12 [1,4,0,0,7,8,2,0,6,11,9,3] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step111325 : Forces 13 101 11 [1,4,0,0,7,8,2,0,6,0,9,3] [] Required := by
  refine splitGap ?_ step178658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178659⟩, step178660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178661⟩, True.intro⟩, step178662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58932 : Forces 13 101 10 [1,4,0,0,7,8,2,0,6,0,9,3] [] Required := by
  refine advance 5 7 ?_ step111325
  decide +kernel

theorem step27207 : Forces 13 101 9 [1,4,0,0,7,8,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step58927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58928⟩, step58929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58930⟩, True.intro⟩, step58931⟩, step58932⟩, True.intro⟩
  decide +kernel

theorem step27208 : Forces 13 101 9 [1,4,0,0,7,0,2,8,6,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58933 : Forces 13 101 10 [1,4,0,0,7,0,2,0,6,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58934 : Forces 13 101 10 [1,4,9,0,7,0,2,0,6,8,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step58935 : Forces 13 101 10 [1,4,0,9,7,0,2,0,6,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c831439882c518828c2),(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step58936 : Forces 13 101 10 [1,4,0,0,7,9,2,0,6,8,0,3] [] Required := by
  refine priced 10000 [(455,p 0x3262d431692a520e250610828f2c518828c2),(454,p 0x3262d431692a520e250610828f2c418820c2),(909,p 0xc98b50b5a4890838b1c318818c2)] ?_
  decide +kernel

theorem step58937 : Forces 13 101 10 [1,4,0,0,7,0,2,9,6,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111326 : Forces 13 101 11 [1,4,0,0,7,0,2,0,6,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111327 : Forces 13 101 11 [1,4,10,0,7,0,2,0,6,8,9,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step111328 : Forces 13 101 11 [1,4,0,10,7,0,2,0,6,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step111329 : Forces 13 101 11 [1,4,0,0,7,10,2,0,6,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111330 : Forces 13 101 11 [1,4,0,0,7,0,2,10,6,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step58938 : Forces 13 101 10 [1,4,0,0,7,0,2,0,6,8,9,3] [] Required := by
  refine splitGap ?_ step111326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111327⟩, step111328⟩, True.intro⟩, step111329⟩, True.intro⟩, step111330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27209 : Forces 13 101 9 [1,4,0,0,7,0,2,0,6,8,0,3] [] Required := by
  refine splitGap ?_ step58933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58934⟩, step58935⟩, True.intro⟩, step58936⟩, True.intro⟩, step58937⟩, True.intro⟩, True.intro⟩, step58938⟩, True.intro⟩
  decide +kernel

theorem step58939 : Forces 13 101 10 [1,4,0,0,7,0,2,0,6,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111331 : Forces 13 101 11 [1,4,9,0,7,0,2,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111332 : Forces 13 101 11 [1,4,9,10,7,0,2,0,6,0,8,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step433643 : Forces 13 101 16 [1,4,9,0,7,10,2,0,6,0,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433644 : Forces 13 101 16 [1,4,9,15,7,10,2,0,6,0,8,3] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step433645 : Forces 13 101 16 [1,4,9,0,7,10,2,15,6,0,8,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step445000 : Forces 13 101 17 [1,4,9,0,7,10,2,0,6,15,8,3] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step445001 : Forces 13 101 17 [1,4,9,16,7,10,2,0,6,15,8,3] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step445002 : Forces 13 101 17 [1,4,9,0,7,10,2,16,6,15,8,3] [] Required := by
  refine priced 10000 [(3333,p 0x2908),(3334,p 0x2108)] ?_
  decide +kernel

theorem step433646 : Forces 13 101 16 [1,4,9,0,7,10,2,0,6,15,8,3] [] Required := by
  refine splitGap ?_ step445000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407559 : Forces 13 101 15 [1,4,9,0,7,10,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step433643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433645⟩, True.intro⟩, step433646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356367 : Forces 13 101 14 [1,4,9,0,7,10,2,0,6,0,8,3] [] Required := by
  refine advance 0 3 ?_ step407559
  decide +kernel

theorem step266627 : Forces 13 101 13 [1,4,9,0,7,10,2,0,6,0,8,3] [] Required := by
  refine advance 1 3 ?_ step356367
  decide +kernel

theorem step178663 : Forces 13 101 12 [1,4,9,0,7,10,2,0,6,0,8,3] [] Required := by
  refine advance 5 7 ?_ step266627
  decide +kernel

theorem step111333 : Forces 13 101 11 [1,4,9,0,7,10,2,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step178663
  decide +kernel

theorem step111334 : Forces 13 101 11 [1,4,9,0,7,0,2,10,6,0,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e4c931478a41852082902),(667,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step111335 : Forces 13 101 11 [1,4,9,0,7,0,2,0,6,10,8,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58940 : Forces 13 101 10 [1,4,9,0,7,0,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step111331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111332⟩, True.intro⟩, step111333⟩, True.intro⟩, step111334⟩, True.intro⟩, step111335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111336 : Forces 13 101 11 [1,4,0,9,7,0,2,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111337 : Forces 13 101 11 [1,4,10,9,7,0,2,0,6,0,8,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step111338 : Forces 13 101 11 [1,4,0,9,7,10,2,0,6,0,8,3] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step111339 : Forces 13 101 11 [1,4,0,9,7,0,2,10,6,0,8,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step111340 : Forces 13 101 11 [1,4,0,9,7,0,2,0,6,10,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step58941 : Forces 13 101 10 [1,4,0,9,7,0,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step111336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111337⟩, True.intro⟩, True.intro⟩, step111338⟩, True.intro⟩, step111339⟩, True.intro⟩, step111340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58942 : Forces 13 101 10 [1,4,0,0,7,9,2,0,6,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58943 : Forces 13 101 10 [1,4,0,0,7,0,2,9,6,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111341 : Forces 13 101 11 [1,4,0,0,7,0,2,0,6,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111342 : Forces 13 101 11 [1,4,10,0,7,0,2,0,6,9,8,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step111343 : Forces 13 101 11 [1,4,0,10,7,0,2,0,6,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step111344 : Forces 13 101 11 [1,4,0,0,7,10,2,0,6,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step111345 : Forces 13 101 11 [1,4,0,0,7,0,2,10,6,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58944 : Forces 13 101 10 [1,4,0,0,7,0,2,0,6,9,8,3] [] Required := by
  refine splitGap ?_ step111341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111342⟩, step111343⟩, True.intro⟩, step111344⟩, True.intro⟩, step111345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27210 : Forces 13 101 9 [1,4,0,0,7,0,2,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step58939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58940⟩, step58941⟩, True.intro⟩, step58942⟩, True.intro⟩, step58943⟩, True.intro⟩, step58944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12434 : Forces 13 101 8 [1,4,0,0,7,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step27204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27205⟩, step27206⟩, True.intro⟩, step27207⟩, True.intro⟩, step27208⟩, True.intro⟩, step27209⟩, step27210⟩, True.intro⟩
  decide +kernel

end Pure13L101
