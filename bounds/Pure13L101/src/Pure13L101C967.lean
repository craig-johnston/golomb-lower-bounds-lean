import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33410 : Forces 13 101 9 [1,3,7,0,6,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step33411 : Forces 13 101 9 [1,3,7,8,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step71774 : Forces 13 101 10 [1,3,7,0,6,8,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step71775 : Forces 13 101 10 [1,3,7,9,6,8,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step296407 : Forces 13 101 13 [1,3,7,0,6,8,9,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296408 : Forces 13 101 13 [1,3,7,12,6,8,9,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373659 : Forces 13 101 14 [1,3,7,0,6,8,9,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373660 : Forces 13 101 14 [1,3,7,13,6,8,9,12,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step437328 : Forces 13 101 16 [1,3,7,0,6,8,9,12,13,5,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step437329 : Forces 13 101 16 [1,3,7,15,6,8,9,12,13,5,0,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step437330 : Forces 13 101 16 [1,3,7,0,6,8,9,12,13,5,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step416388 : Forces 13 101 15 [1,3,7,0,6,8,9,12,13,5,0,2] [] Required := by
  refine splitGap ?_ step437328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437330⟩, True.intro⟩
  decide +kernel

theorem step373661 : Forces 13 101 14 [1,3,7,0,6,8,9,12,13,5,0,2] [] Required := by
  refine advance 4 6 ?_ step416388
  decide +kernel

theorem step373662 : Forces 13 101 14 [1,3,7,0,6,8,9,12,0,5,13,2] [] Required := by
  refine priced 10002 [(1429,p 0x5494a058841842082102),(2857,p 0xa4a42108)] ?_
  decide +kernel

theorem step296409 : Forces 13 101 13 [1,3,7,0,6,8,9,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373661⟩, True.intro⟩, step373662⟩, True.intro⟩
  decide +kernel

theorem step296410 : Forces 13 101 13 [1,3,7,0,6,8,9,0,12,5,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step296411 : Forces 13 101 13 [1,3,7,0,6,8,9,0,0,5,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step205293 : Forces 13 101 12 [1,3,7,0,6,8,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296409⟩, step296410⟩, True.intro⟩, step296411⟩, True.intro⟩
  decide +kernel

theorem step130186 : Forces 13 101 11 [1,3,7,0,6,8,9,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205293
  decide +kernel

theorem step71776 : Forces 13 101 10 [1,3,7,0,6,8,9,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130186
  decide +kernel

theorem step296412 : Forces 13 101 13 [1,3,7,0,6,8,0,9,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296413 : Forces 13 101 13 [1,3,7,12,6,8,0,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373663 : Forces 13 101 14 [1,3,7,0,6,8,12,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373664 : Forces 13 101 14 [1,3,7,13,6,8,12,9,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step437331 : Forces 13 101 16 [1,3,7,0,6,8,12,9,13,5,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step437332 : Forces 13 101 16 [1,3,7,15,6,8,12,9,13,5,0,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step437333 : Forces 13 101 16 [1,3,7,0,6,8,12,9,13,5,15,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step416389 : Forces 13 101 15 [1,3,7,0,6,8,12,9,13,5,0,2] [] Required := by
  refine splitGap ?_ step437331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437333⟩, True.intro⟩
  decide +kernel

theorem step373665 : Forces 13 101 14 [1,3,7,0,6,8,12,9,13,5,0,2] [] Required := by
  refine advance 4 6 ?_ step416389
  decide +kernel

theorem step373666 : Forces 13 101 14 [1,3,7,0,6,8,12,9,0,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296414 : Forces 13 101 13 [1,3,7,0,6,8,12,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step373663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373665⟩, True.intro⟩, step373666⟩, True.intro⟩
  decide +kernel

theorem step373667 : Forces 13 101 14 [1,3,7,0,6,8,0,9,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373668 : Forces 13 101 14 [1,3,7,13,6,8,0,9,12,5,0,2] [] Required := by
  refine collision 2 5 7 10 26 ?_
  decide +kernel

theorem step373669 : Forces 13 101 14 [1,3,7,0,6,8,13,9,12,5,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step373670 : Forces 13 101 14 [1,3,7,0,6,8,0,9,12,5,13,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step296415 : Forces 13 101 13 [1,3,7,0,6,8,0,9,12,5,0,2] [] Required := by
  refine splitGap ?_ step373667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373668⟩, True.intro⟩, True.intro⟩, step373669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373670⟩, True.intro⟩
  decide +kernel

theorem step296416 : Forces 13 101 13 [1,3,7,0,6,8,0,9,0,5,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step205294 : Forces 13 101 12 [1,3,7,0,6,8,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step296412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296413⟩, True.intro⟩, True.intro⟩, step296414⟩, True.intro⟩, step296415⟩, True.intro⟩, step296416⟩, True.intro⟩
  decide +kernel

theorem step130187 : Forces 13 101 11 [1,3,7,0,6,8,0,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205294
  decide +kernel

theorem step71777 : Forces 13 101 10 [1,3,7,0,6,8,0,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130187
  decide +kernel

theorem step71778 : Forces 13 101 10 [1,3,7,0,6,8,0,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71779 : Forces 13 101 10 [1,3,7,0,6,8,0,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33412 : Forces 13 101 9 [1,3,7,0,6,8,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71775⟩, True.intro⟩, True.intro⟩, step71776⟩, step71777⟩, step71778⟩, True.intro⟩, step71779⟩, True.intro⟩
  decide +kernel

theorem step71780 : Forces 13 101 10 [1,3,7,0,6,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step71781 : Forces 13 101 10 [1,3,7,9,6,0,8,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step296417 : Forces 13 101 13 [1,3,7,0,6,9,8,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296418 : Forces 13 101 13 [1,3,7,12,6,9,8,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373671 : Forces 13 101 14 [1,3,7,0,6,9,8,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373672 : Forces 13 101 14 [1,3,7,13,6,9,8,12,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416390 : Forces 13 101 15 [1,3,7,0,6,9,8,12,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416391 : Forces 13 101 15 [1,3,7,14,6,9,8,12,13,5,0,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step416392 : Forces 13 101 15 [1,3,7,0,6,9,8,12,13,5,14,2] [] Required := by
  refine priced 16 [(1,p 0x78c41852082902),(5,p 0x2108)] ?_
  decide +kernel

theorem step373673 : Forces 13 101 14 [1,3,7,0,6,9,8,12,13,5,0,2] [] Required := by
  refine splitGap ?_ step416390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416392⟩, True.intro⟩
  decide +kernel

theorem step373674 : Forces 13 101 14 [1,3,7,0,6,9,8,12,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296419 : Forces 13 101 13 [1,3,7,0,6,9,8,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373673⟩, True.intro⟩, step373674⟩, True.intro⟩
  decide +kernel

theorem step296420 : Forces 13 101 13 [1,3,7,0,6,9,8,0,12,5,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step296421 : Forces 13 101 13 [1,3,7,0,6,9,8,0,0,5,12,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step205295 : Forces 13 101 12 [1,3,7,0,6,9,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296419⟩, step296420⟩, True.intro⟩, step296421⟩, True.intro⟩
  decide +kernel

theorem step130188 : Forces 13 101 11 [1,3,7,0,6,9,8,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205295
  decide +kernel

theorem step71782 : Forces 13 101 10 [1,3,7,0,6,9,8,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130188
  decide +kernel

theorem step296422 : Forces 13 101 13 [1,3,7,0,6,0,8,9,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296423 : Forces 13 101 13 [1,3,7,12,6,0,8,9,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373675 : Forces 13 101 14 [1,3,7,0,6,12,8,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373676 : Forces 13 101 14 [1,3,7,13,6,12,8,9,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step373677 : Forces 13 101 14 [1,3,7,0,6,12,8,9,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373678 : Forces 13 101 14 [1,3,7,0,6,12,8,9,0,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296424 : Forces 13 101 13 [1,3,7,0,6,12,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step373675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373677⟩, True.intro⟩, step373678⟩, True.intro⟩
  decide +kernel

theorem step296425 : Forces 13 101 13 [1,3,7,0,6,0,8,9,12,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step296426 : Forces 13 101 13 [1,3,7,0,6,0,8,9,0,5,12,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step205296 : Forces 13 101 12 [1,3,7,0,6,0,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step296422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296423⟩, True.intro⟩, step296424⟩, True.intro⟩, True.intro⟩, step296425⟩, True.intro⟩, step296426⟩, True.intro⟩
  decide +kernel

theorem step130189 : Forces 13 101 11 [1,3,7,0,6,0,8,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205296
  decide +kernel

theorem step71783 : Forces 13 101 10 [1,3,7,0,6,0,8,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130189
  decide +kernel

theorem step296427 : Forces 13 101 13 [1,3,7,0,6,0,8,0,9,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step296428 : Forces 13 101 13 [1,3,7,12,6,0,8,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step373679 : Forces 13 101 14 [1,3,7,0,6,12,8,0,9,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373680 : Forces 13 101 14 [1,3,7,13,6,12,8,0,9,5,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step373681 : Forces 13 101 14 [1,3,7,0,6,12,8,13,9,5,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step373682 : Forces 13 101 14 [1,3,7,0,6,12,8,0,9,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296429 : Forces 13 101 13 [1,3,7,0,6,12,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step373679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373681⟩, True.intro⟩, True.intro⟩, step373682⟩, True.intro⟩
  decide +kernel

theorem step296430 : Forces 13 101 13 [1,3,7,0,6,0,8,12,9,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296431 : Forces 13 101 13 [1,3,7,0,6,0,8,0,9,5,12,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step205297 : Forces 13 101 12 [1,3,7,0,6,0,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step296427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296428⟩, True.intro⟩, step296429⟩, True.intro⟩, step296430⟩, True.intro⟩, True.intro⟩, step296431⟩, True.intro⟩
  decide +kernel

theorem step130190 : Forces 13 101 11 [1,3,7,0,6,0,8,0,9,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205297
  decide +kernel

theorem step71784 : Forces 13 101 10 [1,3,7,0,6,0,8,0,9,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130190
  decide +kernel

theorem step71785 : Forces 13 101 10 [1,3,7,0,6,0,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33413 : Forces 13 101 9 [1,3,7,0,6,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71781⟩, True.intro⟩, step71782⟩, True.intro⟩, step71783⟩, step71784⟩, True.intro⟩, step71785⟩, True.intro⟩
  decide +kernel

theorem step71786 : Forces 13 101 10 [1,3,7,0,6,0,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step71787 : Forces 13 101 10 [1,3,7,9,6,0,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step296432 : Forces 13 101 13 [1,3,7,0,6,9,0,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296433 : Forces 13 101 13 [1,3,7,12,6,9,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373683 : Forces 13 101 14 [1,3,7,0,6,9,12,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373684 : Forces 13 101 14 [1,3,7,13,6,9,12,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373685 : Forces 13 101 14 [1,3,7,0,6,9,12,8,13,5,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step373686 : Forces 13 101 14 [1,3,7,0,6,9,12,8,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296434 : Forces 13 101 13 [1,3,7,0,6,9,12,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373685⟩, True.intro⟩, step373686⟩, True.intro⟩
  decide +kernel

theorem step373687 : Forces 13 101 14 [1,3,7,0,6,9,0,8,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373688 : Forces 13 101 14 [1,3,7,13,6,9,0,8,12,5,0,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step416393 : Forces 13 101 15 [1,3,7,0,6,9,13,8,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416394 : Forces 13 101 15 [1,3,7,14,6,9,13,8,12,5,0,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step416395 : Forces 13 101 15 [1,3,7,0,6,9,13,8,12,5,14,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step373689 : Forces 13 101 14 [1,3,7,0,6,9,13,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step416393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416395⟩, True.intro⟩
  decide +kernel

theorem step373690 : Forces 13 101 14 [1,3,7,0,6,9,0,8,12,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296435 : Forces 13 101 13 [1,3,7,0,6,9,0,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step373687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373688⟩, True.intro⟩, True.intro⟩, step373689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373690⟩, True.intro⟩
  decide +kernel

theorem step373691 : Forces 13 101 14 [1,3,7,0,6,9,0,8,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step373692 : Forces 13 101 14 [1,3,7,13,6,9,0,8,0,5,12,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446164 : Forces 13 101 17 [1,3,7,0,6,9,13,8,0,5,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446165 : Forces 13 101 17 [1,3,7,16,6,9,13,8,0,5,12,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step446166 : Forces 13 101 17 [1,3,7,0,6,9,13,8,16,5,12,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step437334 : Forces 13 101 16 [1,3,7,0,6,9,13,8,0,5,12,2] [] Required := by
  refine splitGap ?_ step446164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416396 : Forces 13 101 15 [1,3,7,0,6,9,13,8,0,5,12,2] [] Required := by
  refine advance 4 6 ?_ step437334
  decide +kernel

theorem step373693 : Forces 13 101 14 [1,3,7,0,6,9,13,8,0,5,12,2] [] Required := by
  refine advance 10 12 ?_ step416396
  decide +kernel

theorem step373694 : Forces 13 101 14 [1,3,7,0,6,9,0,8,13,5,12,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step296436 : Forces 13 101 13 [1,3,7,0,6,9,0,8,0,5,12,2] [] Required := by
  refine splitGap ?_ step373691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373692⟩, True.intro⟩, True.intro⟩, step373693⟩, True.intro⟩, step373694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205298 : Forces 13 101 12 [1,3,7,0,6,9,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296433⟩, True.intro⟩, True.intro⟩, step296434⟩, True.intro⟩, step296435⟩, True.intro⟩, step296436⟩, True.intro⟩
  decide +kernel

theorem step130191 : Forces 13 101 11 [1,3,7,0,6,9,0,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205298
  decide +kernel

theorem step71788 : Forces 13 101 10 [1,3,7,0,6,9,0,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130191
  decide +kernel

theorem step296437 : Forces 13 101 13 [1,3,7,0,6,0,9,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296438 : Forces 13 101 13 [1,3,7,12,6,0,9,8,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373695 : Forces 13 101 14 [1,3,7,0,6,12,9,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373696 : Forces 13 101 14 [1,3,7,13,6,12,9,8,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step373697 : Forces 13 101 14 [1,3,7,0,6,12,9,8,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373698 : Forces 13 101 14 [1,3,7,0,6,12,9,8,0,5,13,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step296439 : Forces 13 101 13 [1,3,7,0,6,12,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373697⟩, True.intro⟩, step373698⟩, True.intro⟩
  decide +kernel

theorem step296440 : Forces 13 101 13 [1,3,7,0,6,0,9,8,12,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step296441 : Forces 13 101 13 [1,3,7,0,6,0,9,8,0,5,12,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step205299 : Forces 13 101 12 [1,3,7,0,6,0,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296438⟩, True.intro⟩, step296439⟩, True.intro⟩, True.intro⟩, step296440⟩, True.intro⟩, step296441⟩, True.intro⟩
  decide +kernel

theorem step130192 : Forces 13 101 11 [1,3,7,0,6,0,9,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205299
  decide +kernel

theorem step71789 : Forces 13 101 10 [1,3,7,0,6,0,9,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130192
  decide +kernel

theorem step71790 : Forces 13 101 10 [1,3,7,0,6,0,0,8,9,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step71791 : Forces 13 101 10 [1,3,7,0,6,0,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33414 : Forces 13 101 9 [1,3,7,0,6,0,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71787⟩, True.intro⟩, step71788⟩, step71789⟩, True.intro⟩, step71790⟩, True.intro⟩, step71791⟩, True.intro⟩
  decide +kernel

theorem step33415 : Forces 13 101 9 [1,3,7,0,6,0,0,0,8,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33416 : Forces 13 101 9 [1,3,7,0,6,0,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14716 : Forces 13 101 8 [1,3,7,0,6,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33411⟩, True.intro⟩, step33412⟩, step33413⟩, step33414⟩, step33415⟩, True.intro⟩, step33416⟩, True.intro⟩
  decide +kernel

theorem step33417 : Forces 13 101 9 [1,3,0,7,6,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step33418 : Forces 13 101 9 [1,3,8,7,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step71792 : Forces 13 101 10 [1,3,0,7,6,8,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71793 : Forces 13 101 10 [1,3,9,7,6,8,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step130193 : Forces 13 101 11 [1,3,0,7,6,8,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130194 : Forces 13 101 11 [1,3,10,7,6,8,9,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205300 : Forces 13 101 12 [1,3,0,7,6,8,9,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205301 : Forces 13 101 12 [1,3,11,7,6,8,9,10,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205302 : Forces 13 101 12 [1,3,0,7,6,8,9,10,11,5,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step205303 : Forces 13 101 12 [1,3,0,7,6,8,9,10,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130195 : Forces 13 101 11 [1,3,0,7,6,8,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205302⟩, True.intro⟩, step205303⟩, True.intro⟩
  decide +kernel

theorem step205304 : Forces 13 101 12 [1,3,0,7,6,8,9,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205305 : Forces 13 101 12 [1,3,11,7,6,8,9,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205306 : Forces 13 101 12 [1,3,0,7,6,8,9,11,10,5,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step205307 : Forces 13 101 12 [1,3,0,7,6,8,9,0,10,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130196 : Forces 13 101 11 [1,3,0,7,6,8,9,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205306⟩, True.intro⟩, True.intro⟩, step205307⟩, True.intro⟩
  decide +kernel

theorem step130197 : Forces 13 101 11 [1,3,0,7,6,8,9,0,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71794 : Forces 13 101 10 [1,3,0,7,6,8,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130195⟩, step130196⟩, True.intro⟩, step130197⟩, True.intro⟩
  decide +kernel

theorem step130198 : Forces 13 101 11 [1,3,0,7,6,8,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130199 : Forces 13 101 11 [1,3,10,7,6,8,0,9,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205308 : Forces 13 101 12 [1,3,0,7,6,8,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205309 : Forces 13 101 12 [1,3,11,7,6,8,10,9,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205310 : Forces 13 101 12 [1,3,0,7,6,8,10,9,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205311 : Forces 13 101 12 [1,3,0,7,6,8,10,9,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130200 : Forces 13 101 11 [1,3,0,7,6,8,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205310⟩, True.intro⟩, step205311⟩, True.intro⟩
  decide +kernel

theorem step130201 : Forces 13 101 11 [1,3,0,7,6,8,0,9,10,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step205312 : Forces 13 101 12 [1,3,0,7,6,8,0,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step205313 : Forces 13 101 12 [1,3,11,7,6,8,0,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step446167 : Forces 13 101 17 [1,3,0,7,6,8,11,9,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446168 : Forces 13 101 17 [1,3,16,7,6,8,11,9,0,5,10,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step446169 : Forces 13 101 17 [1,3,0,7,6,8,11,9,16,5,10,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step437335 : Forces 13 101 16 [1,3,0,7,6,8,11,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step446167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416397 : Forces 13 101 15 [1,3,0,7,6,8,11,9,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437335
  decide +kernel

theorem step373699 : Forces 13 101 14 [1,3,0,7,6,8,11,9,0,5,10,2] [] Required := by
  refine advance 4 6 ?_ step416397
  decide +kernel

theorem step296442 : Forces 13 101 13 [1,3,0,7,6,8,11,9,0,5,10,2] [] Required := by
  refine advance 3 5 ?_ step373699
  decide +kernel

theorem step205314 : Forces 13 101 12 [1,3,0,7,6,8,11,9,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296442
  decide +kernel

theorem step450616 : Forces 13 101 19 [1,3,0,7,6,8,0,9,11,5,10,2] [18] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450617 : Forces 13 101 19 [1,3,18,7,6,8,0,9,11,5,10,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step450618 : Forces 13 101 19 [1,3,0,7,6,8,18,9,11,5,10,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step449724 : Forces 13 101 18 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine splitGap ?_ step450616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446170 : Forces 13 101 17 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 9 12 ?_ step449724
  decide +kernel

theorem step437336 : Forces 13 101 16 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 8 10 ?_ step446170
  decide +kernel

theorem step416398 : Forces 13 101 15 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437336
  decide +kernel

theorem step373700 : Forces 13 101 14 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 4 6 ?_ step416398
  decide +kernel

theorem step296443 : Forces 13 101 13 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 3 5 ?_ step373700
  decide +kernel

theorem step205315 : Forces 13 101 12 [1,3,0,7,6,8,0,9,11,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296443
  decide +kernel

theorem step130202 : Forces 13 101 11 [1,3,0,7,6,8,0,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step205312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205314⟩, True.intro⟩, step205315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71795 : Forces 13 101 10 [1,3,0,7,6,8,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130200⟩, True.intro⟩, step130201⟩, True.intro⟩, step130202⟩, True.intro⟩
  decide +kernel

theorem step71796 : Forces 13 101 10 [1,3,0,7,6,8,0,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71797 : Forces 13 101 10 [1,3,0,7,6,8,0,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33419 : Forces 13 101 9 [1,3,0,7,6,8,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71794⟩, step71795⟩, step71796⟩, True.intro⟩, step71797⟩, True.intro⟩
  decide +kernel

theorem step71798 : Forces 13 101 10 [1,3,0,7,6,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71799 : Forces 13 101 10 [1,3,9,7,6,0,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step130203 : Forces 13 101 11 [1,3,0,7,6,9,8,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130204 : Forces 13 101 11 [1,3,10,7,6,9,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step205316 : Forces 13 101 12 [1,3,0,7,6,9,8,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205317 : Forces 13 101 12 [1,3,11,7,6,9,8,10,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step205318 : Forces 13 101 12 [1,3,0,7,6,9,8,10,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205319 : Forces 13 101 12 [1,3,0,7,6,9,8,10,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130205 : Forces 13 101 11 [1,3,0,7,6,9,8,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205318⟩, True.intro⟩, step205319⟩, True.intro⟩
  decide +kernel

theorem step130206 : Forces 13 101 11 [1,3,0,7,6,9,8,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130207 : Forces 13 101 11 [1,3,0,7,6,9,8,0,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71800 : Forces 13 101 10 [1,3,0,7,6,9,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130205⟩, step130206⟩, True.intro⟩, step130207⟩, True.intro⟩
  decide +kernel

theorem step130208 : Forces 13 101 11 [1,3,0,7,6,0,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130209 : Forces 13 101 11 [1,3,10,7,6,0,8,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step205320 : Forces 13 101 12 [1,3,0,7,6,10,8,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205321 : Forces 13 101 12 [1,3,11,7,6,10,8,9,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205322 : Forces 13 101 12 [1,3,0,7,6,10,8,9,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205323 : Forces 13 101 12 [1,3,0,7,6,10,8,9,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130210 : Forces 13 101 11 [1,3,0,7,6,10,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205322⟩, True.intro⟩, step205323⟩, True.intro⟩
  decide +kernel

theorem step130211 : Forces 13 101 11 [1,3,0,7,6,0,8,9,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step130212 : Forces 13 101 11 [1,3,0,7,6,0,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71801 : Forces 13 101 10 [1,3,0,7,6,0,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130209⟩, True.intro⟩, True.intro⟩, step130210⟩, True.intro⟩, True.intro⟩, step130211⟩, True.intro⟩, step130212⟩, True.intro⟩
  decide +kernel

theorem step130213 : Forces 13 101 11 [1,3,0,7,6,0,8,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130214 : Forces 13 101 11 [1,3,10,7,6,0,8,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205324 : Forces 13 101 12 [1,3,0,7,6,10,8,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205325 : Forces 13 101 12 [1,3,11,7,6,10,8,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205326 : Forces 13 101 12 [1,3,0,7,6,10,8,11,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205327 : Forces 13 101 12 [1,3,0,7,6,10,8,0,9,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130215 : Forces 13 101 11 [1,3,0,7,6,10,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205326⟩, True.intro⟩, True.intro⟩, step205327⟩, True.intro⟩
  decide +kernel

theorem step130216 : Forces 13 101 11 [1,3,0,7,6,0,8,10,9,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step205328 : Forces 13 101 12 [1,3,0,7,6,0,8,0,9,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205329 : Forces 13 101 12 [1,3,11,7,6,0,8,0,9,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205330 : Forces 13 101 12 [1,3,0,7,6,11,8,0,9,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step205331 : Forces 13 101 12 [1,3,0,7,6,0,8,11,9,5,10,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step130217 : Forces 13 101 11 [1,3,0,7,6,0,8,0,9,5,10,2] [] Required := by
  refine splitGap ?_ step205328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205329⟩, True.intro⟩, True.intro⟩, step205330⟩, True.intro⟩, step205331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71802 : Forces 13 101 10 [1,3,0,7,6,0,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130214⟩, True.intro⟩, True.intro⟩, step130215⟩, True.intro⟩, step130216⟩, True.intro⟩, True.intro⟩, step130217⟩, True.intro⟩
  decide +kernel

theorem step130218 : Forces 13 101 11 [1,3,0,7,6,0,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130219 : Forces 13 101 11 [1,3,10,7,6,0,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130220 : Forces 13 101 11 [1,3,0,7,6,10,8,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step296444 : Forces 13 101 13 [1,3,0,7,6,0,8,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296445 : Forces 13 101 13 [1,3,12,7,6,0,8,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296446 : Forces 13 101 13 [1,3,0,7,6,12,8,10,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296447 : Forces 13 101 13 [1,3,0,7,6,0,8,10,12,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step205332 : Forces 13 101 12 [1,3,0,7,6,0,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296445⟩, True.intro⟩, True.intro⟩, step296446⟩, True.intro⟩, True.intro⟩, step296447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130221 : Forces 13 101 11 [1,3,0,7,6,0,8,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205332
  decide +kernel

theorem step296448 : Forces 13 101 13 [1,3,0,7,6,0,8,0,10,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296449 : Forces 13 101 13 [1,3,12,7,6,0,8,0,10,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296450 : Forces 13 101 13 [1,3,0,7,6,12,8,0,10,5,9,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step296451 : Forces 13 101 13 [1,3,0,7,6,0,8,12,10,5,9,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step205333 : Forces 13 101 12 [1,3,0,7,6,0,8,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step296448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296449⟩, True.intro⟩, True.intro⟩, step296450⟩, True.intro⟩, step296451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130222 : Forces 13 101 11 [1,3,0,7,6,0,8,0,10,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205333
  decide +kernel

theorem step71803 : Forces 13 101 10 [1,3,0,7,6,0,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130219⟩, True.intro⟩, True.intro⟩, step130220⟩, True.intro⟩, step130221⟩, step130222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33420 : Forces 13 101 9 [1,3,0,7,6,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71799⟩, True.intro⟩, True.intro⟩, step71800⟩, True.intro⟩, step71801⟩, step71802⟩, True.intro⟩, step71803⟩, True.intro⟩
  decide +kernel

theorem step71804 : Forces 13 101 10 [1,3,0,7,6,0,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step71805 : Forces 13 101 10 [1,3,9,7,6,0,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step130223 : Forces 13 101 11 [1,3,0,7,6,9,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130224 : Forces 13 101 11 [1,3,10,7,6,9,0,8,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step205334 : Forces 13 101 12 [1,3,0,7,6,9,10,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205335 : Forces 13 101 12 [1,3,11,7,6,9,10,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step205336 : Forces 13 101 12 [1,3,0,7,6,9,10,8,11,5,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step205337 : Forces 13 101 12 [1,3,0,7,6,9,10,8,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130225 : Forces 13 101 11 [1,3,0,7,6,9,10,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205336⟩, True.intro⟩, step205337⟩, True.intro⟩
  decide +kernel

theorem step130226 : Forces 13 101 11 [1,3,0,7,6,9,0,8,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130227 : Forces 13 101 11 [1,3,0,7,6,9,0,8,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71806 : Forces 13 101 10 [1,3,0,7,6,9,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130225⟩, True.intro⟩, step130226⟩, True.intro⟩, step130227⟩, True.intro⟩
  decide +kernel

theorem step130228 : Forces 13 101 11 [1,3,0,7,6,0,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130229 : Forces 13 101 11 [1,3,10,7,6,0,9,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step205338 : Forces 13 101 12 [1,3,0,7,6,10,9,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205339 : Forces 13 101 12 [1,3,11,7,6,10,9,8,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 27 ?_
  decide +kernel

theorem step205340 : Forces 13 101 12 [1,3,0,7,6,10,9,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205341 : Forces 13 101 12 [1,3,0,7,6,10,9,8,0,5,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step130230 : Forces 13 101 11 [1,3,0,7,6,10,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205340⟩, True.intro⟩, step205341⟩, True.intro⟩
  decide +kernel

theorem step130231 : Forces 13 101 11 [1,3,0,7,6,0,9,8,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step130232 : Forces 13 101 11 [1,3,0,7,6,0,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71807 : Forces 13 101 10 [1,3,0,7,6,0,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130229⟩, True.intro⟩, True.intro⟩, step130230⟩, True.intro⟩, True.intro⟩, step130231⟩, True.intro⟩, step130232⟩, True.intro⟩
  decide +kernel

theorem step71808 : Forces 13 101 10 [1,3,0,7,6,0,0,8,9,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41544831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step130233 : Forces 13 101 11 [1,3,0,7,6,0,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step130234 : Forces 13 101 11 [1,3,10,7,6,0,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130235 : Forces 13 101 11 [1,3,0,7,6,10,0,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step296452 : Forces 13 101 13 [1,3,0,7,6,0,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296453 : Forces 13 101 13 [1,3,12,7,6,0,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296454 : Forces 13 101 13 [1,3,0,7,6,12,10,8,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296455 : Forces 13 101 13 [1,3,0,7,6,0,10,8,12,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step205342 : Forces 13 101 12 [1,3,0,7,6,0,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296453⟩, True.intro⟩, True.intro⟩, step296454⟩, True.intro⟩, True.intro⟩, step296455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130236 : Forces 13 101 11 [1,3,0,7,6,0,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205342
  decide +kernel

theorem step130237 : Forces 13 101 11 [1,3,0,7,6,0,0,8,10,5,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step71809 : Forces 13 101 10 [1,3,0,7,6,0,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130234⟩, True.intro⟩, True.intro⟩, step130235⟩, step130236⟩, True.intro⟩, step130237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33421 : Forces 13 101 9 [1,3,0,7,6,0,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71805⟩, True.intro⟩, True.intro⟩, step71806⟩, step71807⟩, True.intro⟩, step71808⟩, True.intro⟩, step71809⟩, True.intro⟩
  decide +kernel

theorem step33422 : Forces 13 101 9 [1,3,0,7,6,0,0,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step33423 : Forces 13 101 9 [1,3,0,7,6,0,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step14717 : Forces 13 101 8 [1,3,0,7,6,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33418⟩, True.intro⟩, True.intro⟩, step33419⟩, step33420⟩, step33421⟩, step33422⟩, True.intro⟩, step33423⟩, True.intro⟩
  decide +kernel

end Pure13L101
