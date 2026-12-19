import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33459 : Forces 13 101 9 [1,3,7,0,0,6,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step33460 : Forces 13 101 9 [1,3,7,8,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step71920 : Forces 13 101 10 [1,3,7,0,8,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step71921 : Forces 13 101 10 [1,3,7,9,8,6,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step296502 : Forces 13 101 13 [1,3,7,0,8,6,9,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296503 : Forces 13 101 13 [1,3,7,12,8,6,9,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373768 : Forces 13 101 14 [1,3,7,0,8,6,9,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373769 : Forces 13 101 14 [1,3,7,13,8,6,9,12,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373770 : Forces 13 101 14 [1,3,7,0,8,6,9,12,13,5,0,2] [] Required := by
  refine priced 9999 [(769,p 0x19316a18b48b5a078c41862083102),(4616,p 0x5ad6)] ?_
  decide +kernel

theorem step373771 : Forces 13 101 14 [1,3,7,0,8,6,9,12,0,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296504 : Forces 13 101 13 [1,3,7,0,8,6,9,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373770⟩, True.intro⟩, step373771⟩, True.intro⟩
  decide +kernel

theorem step296505 : Forces 13 101 13 [1,3,7,0,8,6,9,0,12,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830841478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step296506 : Forces 13 101 13 [1,3,7,0,8,6,9,0,0,5,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step205494 : Forces 13 101 12 [1,3,7,0,8,6,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296504⟩, step296505⟩, True.intro⟩, step296506⟩, True.intro⟩
  decide +kernel

theorem step130448 : Forces 13 101 11 [1,3,7,0,8,6,9,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205494
  decide +kernel

theorem step71922 : Forces 13 101 10 [1,3,7,0,8,6,9,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130448
  decide +kernel

theorem step296507 : Forces 13 101 13 [1,3,7,0,8,6,0,9,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296508 : Forces 13 101 13 [1,3,7,12,8,6,0,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373772 : Forces 13 101 14 [1,3,7,0,8,6,12,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373773 : Forces 13 101 14 [1,3,7,13,8,6,12,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373774 : Forces 13 101 14 [1,3,7,0,8,6,12,9,13,5,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step373775 : Forces 13 101 14 [1,3,7,0,8,6,12,9,0,5,13,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step296509 : Forces 13 101 13 [1,3,7,0,8,6,12,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step373772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373774⟩, True.intro⟩, step373775⟩, True.intro⟩
  decide +kernel

theorem step373776 : Forces 13 101 14 [1,3,7,0,8,6,0,9,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373777 : Forces 13 101 14 [1,3,7,13,8,6,0,9,12,5,0,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437369 : Forces 13 101 16 [1,3,7,0,8,6,13,9,12,5,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step437370 : Forces 13 101 16 [1,3,7,15,8,6,13,9,12,5,0,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step437371 : Forces 13 101 16 [1,3,7,0,8,6,13,9,12,5,15,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step416431 : Forces 13 101 15 [1,3,7,0,8,6,13,9,12,5,0,2] [] Required := by
  refine splitGap ?_ step437369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437371⟩, True.intro⟩
  decide +kernel

theorem step373778 : Forces 13 101 14 [1,3,7,0,8,6,13,9,12,5,0,2] [] Required := by
  refine advance 4 6 ?_ step416431
  decide +kernel

theorem step373779 : Forces 13 101 14 [1,3,7,0,8,6,0,9,12,5,13,2] [] Required := by
  refine priced 10004 [(667,p 0xa92730839468c41862083102),(2000,p 0x3c73982108)] ?_
  decide +kernel

theorem step296510 : Forces 13 101 13 [1,3,7,0,8,6,0,9,12,5,0,2] [] Required := by
  refine splitGap ?_ step373776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373777⟩, True.intro⟩, True.intro⟩, step373778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373779⟩, True.intro⟩
  decide +kernel

theorem step296511 : Forces 13 101 13 [1,3,7,0,8,6,0,9,0,5,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step205495 : Forces 13 101 12 [1,3,7,0,8,6,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step296507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296508⟩, True.intro⟩, True.intro⟩, step296509⟩, True.intro⟩, step296510⟩, True.intro⟩, step296511⟩, True.intro⟩
  decide +kernel

theorem step130449 : Forces 13 101 11 [1,3,7,0,8,6,0,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205495
  decide +kernel

theorem step71923 : Forces 13 101 10 [1,3,7,0,8,6,0,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130449
  decide +kernel

theorem step71924 : Forces 13 101 10 [1,3,7,0,8,6,0,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71925 : Forces 13 101 10 [1,3,7,0,8,6,0,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33461 : Forces 13 101 9 [1,3,7,0,8,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71921⟩, True.intro⟩, True.intro⟩, step71922⟩, step71923⟩, step71924⟩, True.intro⟩, step71925⟩, True.intro⟩
  decide +kernel

theorem step71926 : Forces 13 101 10 [1,3,7,0,0,6,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step71927 : Forces 13 101 10 [1,3,7,9,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step296512 : Forces 13 101 13 [1,3,7,0,9,6,8,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296513 : Forces 13 101 13 [1,3,7,12,9,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373780 : Forces 13 101 14 [1,3,7,0,9,6,8,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373781 : Forces 13 101 14 [1,3,7,13,9,6,8,12,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step446175 : Forces 13 101 17 [1,3,7,0,9,6,8,12,13,5,0,2] [16] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step446176 : Forces 13 101 17 [1,3,7,16,9,6,8,12,13,5,0,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step446177 : Forces 13 101 17 [1,3,7,0,9,6,8,12,13,5,16,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step437372 : Forces 13 101 16 [1,3,7,0,9,6,8,12,13,5,0,2] [] Required := by
  refine splitGap ?_ step446175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446177⟩, True.intro⟩
  decide +kernel

theorem step416432 : Forces 13 101 15 [1,3,7,0,9,6,8,12,13,5,0,2] [] Required := by
  refine advance 4 6 ?_ step437372
  decide +kernel

theorem step373782 : Forces 13 101 14 [1,3,7,0,9,6,8,12,13,5,0,2] [] Required := by
  refine advance 5 7 ?_ step416432
  decide +kernel

theorem step373783 : Forces 13 101 14 [1,3,7,0,9,6,8,12,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296514 : Forces 13 101 13 [1,3,7,0,9,6,8,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373782⟩, True.intro⟩, step373783⟩, True.intro⟩
  decide +kernel

theorem step296515 : Forces 13 101 13 [1,3,7,0,9,6,8,0,12,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830841478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step296516 : Forces 13 101 13 [1,3,7,0,9,6,8,0,0,5,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step205496 : Forces 13 101 12 [1,3,7,0,9,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296514⟩, step296515⟩, True.intro⟩, step296516⟩, True.intro⟩
  decide +kernel

theorem step130450 : Forces 13 101 11 [1,3,7,0,9,6,8,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205496
  decide +kernel

theorem step71928 : Forces 13 101 10 [1,3,7,0,9,6,8,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130450
  decide +kernel

theorem step71929 : Forces 13 101 10 [1,3,7,0,0,6,8,9,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step71930 : Forces 13 101 10 [1,3,7,0,0,6,8,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step71931 : Forces 13 101 10 [1,3,7,0,0,6,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33462 : Forces 13 101 9 [1,3,7,0,0,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71927⟩, step71928⟩, True.intro⟩, True.intro⟩, step71929⟩, step71930⟩, True.intro⟩, step71931⟩, True.intro⟩
  decide +kernel

theorem step71932 : Forces 13 101 10 [1,3,7,0,0,6,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step71933 : Forces 13 101 10 [1,3,7,9,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step296517 : Forces 13 101 13 [1,3,7,0,9,6,0,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296518 : Forces 13 101 13 [1,3,7,12,9,6,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373784 : Forces 13 101 14 [1,3,7,0,9,6,12,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373785 : Forces 13 101 14 [1,3,7,13,9,6,12,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373786 : Forces 13 101 14 [1,3,7,0,9,6,12,8,13,5,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step373787 : Forces 13 101 14 [1,3,7,0,9,6,12,8,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296519 : Forces 13 101 13 [1,3,7,0,9,6,12,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373786⟩, True.intro⟩, step373787⟩, True.intro⟩
  decide +kernel

theorem step373788 : Forces 13 101 14 [1,3,7,0,9,6,0,8,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373789 : Forces 13 101 14 [1,3,7,13,9,6,0,8,12,5,0,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step416433 : Forces 13 101 15 [1,3,7,0,9,6,13,8,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416434 : Forces 13 101 15 [1,3,7,14,9,6,13,8,12,5,0,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step416435 : Forces 13 101 15 [1,3,7,0,9,6,13,8,12,5,14,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step373790 : Forces 13 101 14 [1,3,7,0,9,6,13,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step416433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416435⟩, True.intro⟩
  decide +kernel

theorem step373791 : Forces 13 101 14 [1,3,7,0,9,6,0,8,12,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296520 : Forces 13 101 13 [1,3,7,0,9,6,0,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step373788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373789⟩, True.intro⟩, True.intro⟩, step373790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373791⟩, True.intro⟩
  decide +kernel

theorem step373792 : Forces 13 101 14 [1,3,7,0,9,6,0,8,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step373793 : Forces 13 101 14 [1,3,7,13,9,6,0,8,0,5,12,2] [] Required := by
  refine priced 4 [(1,p 0x1525282241cc),(1,p 0x4a52)] ?_
  decide +kernel

theorem step373794 : Forces 13 101 14 [1,3,7,0,9,6,13,8,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step373795 : Forces 13 101 14 [1,3,7,0,9,6,0,8,13,5,12,2] [] Required := by
  refine priced 10000 [(3333,p 0xf1ce6122106),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step296521 : Forces 13 101 13 [1,3,7,0,9,6,0,8,0,5,12,2] [] Required := by
  refine splitGap ?_ step373792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373793⟩, True.intro⟩, True.intro⟩, step373794⟩, True.intro⟩, step373795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205497 : Forces 13 101 12 [1,3,7,0,9,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296518⟩, True.intro⟩, True.intro⟩, step296519⟩, True.intro⟩, step296520⟩, True.intro⟩, step296521⟩, True.intro⟩
  decide +kernel

theorem step130451 : Forces 13 101 11 [1,3,7,0,9,6,0,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205497
  decide +kernel

theorem step71934 : Forces 13 101 10 [1,3,7,0,9,6,0,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130451
  decide +kernel

theorem step71935 : Forces 13 101 10 [1,3,7,0,0,6,9,8,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281e58841842082102),(1,p 0xc98b51529281a2108),(2,p 0x294a)] ?_
  decide +kernel

theorem step71936 : Forces 13 101 10 [1,3,7,0,0,6,0,8,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step71937 : Forces 13 101 10 [1,3,7,0,0,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33463 : Forces 13 101 9 [1,3,7,0,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71933⟩, step71934⟩, True.intro⟩, step71935⟩, True.intro⟩, step71936⟩, True.intro⟩, step71937⟩, True.intro⟩
  decide +kernel

theorem step71938 : Forces 13 101 10 [1,3,7,0,0,6,0,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step71939 : Forces 13 101 10 [1,3,7,9,0,6,0,0,8,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step71940 : Forces 13 101 10 [1,3,7,0,9,6,0,0,8,5,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step71941 : Forces 13 101 10 [1,3,7,0,0,6,9,0,8,5,0,2] [] Required := by
  refine priced 9998 [(185,p 0x3262d4316932520e29062678c41862083102),(1111,p 0x3262d431692a4a0e21061e68841842082102),(926,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step71942 : Forces 13 101 10 [1,3,7,0,0,6,0,9,8,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step71943 : Forces 13 101 10 [1,3,7,0,0,6,0,0,8,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33464 : Forces 13 101 9 [1,3,7,0,0,6,0,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step71938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71939⟩, step71940⟩, True.intro⟩, step71941⟩, step71942⟩, True.intro⟩, True.intro⟩, step71943⟩, True.intro⟩
  decide +kernel

theorem step33465 : Forces 13 101 9 [1,3,7,0,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14724 : Forces 13 101 8 [1,3,7,0,0,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33460⟩, step33461⟩, True.intro⟩, step33462⟩, step33463⟩, step33464⟩, True.intro⟩, step33465⟩, True.intro⟩
  decide +kernel

theorem step33466 : Forces 13 101 9 [1,3,0,7,0,6,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step33467 : Forces 13 101 9 [1,3,8,7,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step71944 : Forces 13 101 10 [1,3,0,7,8,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71945 : Forces 13 101 10 [1,3,9,7,8,6,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step71946 : Forces 13 101 10 [1,3,0,7,8,6,9,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130452 : Forces 13 101 11 [1,3,0,7,8,6,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130453 : Forces 13 101 11 [1,3,10,7,8,6,0,9,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205498 : Forces 13 101 12 [1,3,0,7,8,6,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205499 : Forces 13 101 12 [1,3,11,7,8,6,10,9,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step205500 : Forces 13 101 12 [1,3,0,7,8,6,10,9,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205501 : Forces 13 101 12 [1,3,0,7,8,6,10,9,0,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130454 : Forces 13 101 11 [1,3,0,7,8,6,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205500⟩, True.intro⟩, step205501⟩, True.intro⟩
  decide +kernel

theorem step130455 : Forces 13 101 11 [1,3,0,7,8,6,0,9,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130456 : Forces 13 101 11 [1,3,0,7,8,6,0,9,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71947 : Forces 13 101 10 [1,3,0,7,8,6,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130454⟩, True.intro⟩, step130455⟩, True.intro⟩, step130456⟩, True.intro⟩
  decide +kernel

theorem step71948 : Forces 13 101 10 [1,3,0,7,8,6,0,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71949 : Forces 13 101 10 [1,3,0,7,8,6,0,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33468 : Forces 13 101 9 [1,3,0,7,8,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71946⟩, step71947⟩, step71948⟩, True.intro⟩, step71949⟩, True.intro⟩
  decide +kernel

theorem step71950 : Forces 13 101 10 [1,3,0,7,0,6,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step71951 : Forces 13 101 10 [1,3,9,7,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step130457 : Forces 13 101 11 [1,3,0,7,9,6,8,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130458 : Forces 13 101 11 [1,3,10,7,9,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step205502 : Forces 13 101 12 [1,3,0,7,9,6,8,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205503 : Forces 13 101 12 [1,3,11,7,9,6,8,10,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step205504 : Forces 13 101 12 [1,3,0,7,9,6,8,10,11,5,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step205505 : Forces 13 101 12 [1,3,0,7,9,6,8,10,0,5,11,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step130459 : Forces 13 101 11 [1,3,0,7,9,6,8,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205504⟩, True.intro⟩, step205505⟩, True.intro⟩
  decide +kernel

theorem step130460 : Forces 13 101 11 [1,3,0,7,9,6,8,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130461 : Forces 13 101 11 [1,3,0,7,9,6,8,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71952 : Forces 13 101 10 [1,3,0,7,9,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130459⟩, step130460⟩, True.intro⟩, step130461⟩, True.intro⟩
  decide +kernel

theorem step130462 : Forces 13 101 11 [1,3,0,7,0,6,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130463 : Forces 13 101 11 [1,3,10,7,0,6,8,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step130464 : Forces 13 101 11 [1,3,0,7,10,6,8,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130465 : Forces 13 101 11 [1,3,0,7,0,6,8,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step130466 : Forces 13 101 11 [1,3,0,7,0,6,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71953 : Forces 13 101 10 [1,3,0,7,0,6,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130463⟩, True.intro⟩, step130464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130465⟩, True.intro⟩, step130466⟩, True.intro⟩
  decide +kernel

theorem step71954 : Forces 13 101 10 [1,3,0,7,0,6,8,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step71955 : Forces 13 101 10 [1,3,0,7,0,6,8,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33469 : Forces 13 101 9 [1,3,0,7,0,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71951⟩, True.intro⟩, step71952⟩, True.intro⟩, True.intro⟩, step71953⟩, step71954⟩, True.intro⟩, step71955⟩, True.intro⟩
  decide +kernel

theorem step71956 : Forces 13 101 10 [1,3,0,7,0,6,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71957 : Forces 13 101 10 [1,3,9,7,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130467 : Forces 13 101 11 [1,3,0,7,9,6,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130468 : Forces 13 101 11 [1,3,10,7,9,6,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step130469 : Forces 13 101 11 [1,3,0,7,9,6,10,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130470 : Forces 13 101 11 [1,3,0,7,9,6,0,8,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130471 : Forces 13 101 11 [1,3,0,7,9,6,0,8,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71958 : Forces 13 101 10 [1,3,0,7,9,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130469⟩, True.intro⟩, step130470⟩, True.intro⟩, step130471⟩, True.intro⟩
  decide +kernel

theorem step130472 : Forces 13 101 11 [1,3,0,7,0,6,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130473 : Forces 13 101 11 [1,3,10,7,0,6,9,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step130474 : Forces 13 101 11 [1,3,0,7,10,6,9,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130475 : Forces 13 101 11 [1,3,0,7,0,6,9,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130476 : Forces 13 101 11 [1,3,0,7,0,6,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71959 : Forces 13 101 10 [1,3,0,7,0,6,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130473⟩, True.intro⟩, step130474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130475⟩, True.intro⟩, step130476⟩, True.intro⟩
  decide +kernel

theorem step130477 : Forces 13 101 11 [1,3,0,7,0,6,0,8,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130478 : Forces 13 101 11 [1,3,10,7,0,6,0,8,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step130479 : Forces 13 101 11 [1,3,0,7,10,6,0,8,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130480 : Forces 13 101 11 [1,3,0,7,0,6,10,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step130481 : Forces 13 101 11 [1,3,0,7,0,6,0,8,9,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step71960 : Forces 13 101 10 [1,3,0,7,0,6,0,8,9,5,0,2] [] Required := by
  refine splitGap ?_ step130477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130478⟩, True.intro⟩, step130479⟩, True.intro⟩, step130480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130481⟩, True.intro⟩
  decide +kernel

theorem step130482 : Forces 13 101 11 [1,3,0,7,0,6,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130483 : Forces 13 101 11 [1,3,10,7,0,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130484 : Forces 13 101 11 [1,3,0,7,10,6,0,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130485 : Forces 13 101 11 [1,3,0,7,0,6,10,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130486 : Forces 13 101 11 [1,3,0,7,0,6,0,8,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step71961 : Forces 13 101 10 [1,3,0,7,0,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130483⟩, True.intro⟩, step130484⟩, True.intro⟩, step130485⟩, True.intro⟩, step130486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33470 : Forces 13 101 9 [1,3,0,7,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71957⟩, True.intro⟩, step71958⟩, True.intro⟩, step71959⟩, True.intro⟩, step71960⟩, True.intro⟩, step71961⟩, True.intro⟩
  decide +kernel

theorem step71962 : Forces 13 101 10 [1,3,0,7,0,6,0,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71963 : Forces 13 101 10 [1,3,9,7,0,6,0,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130487 : Forces 13 101 11 [1,3,0,7,9,6,0,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130488 : Forces 13 101 11 [1,3,10,7,9,6,0,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step130489 : Forces 13 101 11 [1,3,0,7,9,6,10,0,8,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step205506 : Forces 13 101 12 [1,3,0,7,9,6,0,10,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205507 : Forces 13 101 12 [1,3,11,7,9,6,0,10,8,5,0,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step205508 : Forces 13 101 12 [1,3,0,7,9,6,11,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205509 : Forces 13 101 12 [1,3,0,7,9,6,0,10,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130490 : Forces 13 101 11 [1,3,0,7,9,6,0,10,8,5,0,2] [] Required := by
  refine splitGap ?_ step205506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205509⟩, True.intro⟩
  decide +kernel

theorem step130491 : Forces 13 101 11 [1,3,0,7,9,6,0,0,8,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71964 : Forces 13 101 10 [1,3,0,7,9,6,0,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130489⟩, step130490⟩, True.intro⟩, True.intro⟩, step130491⟩, True.intro⟩
  decide +kernel

theorem step71965 : Forces 13 101 10 [1,3,0,7,0,6,9,0,8,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130492 : Forces 13 101 11 [1,3,0,7,0,6,0,9,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130493 : Forces 13 101 11 [1,3,10,7,0,6,0,9,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step130494 : Forces 13 101 11 [1,3,0,7,10,6,0,9,8,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130495 : Forces 13 101 11 [1,3,0,7,0,6,10,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step130496 : Forces 13 101 11 [1,3,0,7,0,6,0,9,8,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step71966 : Forces 13 101 10 [1,3,0,7,0,6,0,9,8,5,0,2] [] Required := by
  refine splitGap ?_ step130492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130493⟩, True.intro⟩, step130494⟩, True.intro⟩, step130495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130496⟩, True.intro⟩
  decide +kernel

theorem step130497 : Forces 13 101 11 [1,3,0,7,0,6,0,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130498 : Forces 13 101 11 [1,3,10,7,0,6,0,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130499 : Forces 13 101 11 [1,3,0,7,10,6,0,0,8,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130500 : Forces 13 101 11 [1,3,0,7,0,6,10,0,8,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130501 : Forces 13 101 11 [1,3,0,7,0,6,0,10,8,5,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71967 : Forces 13 101 10 [1,3,0,7,0,6,0,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130498⟩, True.intro⟩, step130499⟩, True.intro⟩, step130500⟩, step130501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33471 : Forces 13 101 9 [1,3,0,7,0,6,0,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step71962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71963⟩, True.intro⟩, step71964⟩, True.intro⟩, step71965⟩, step71966⟩, True.intro⟩, True.intro⟩, step71967⟩, True.intro⟩
  decide +kernel

theorem step71968 : Forces 13 101 10 [1,3,0,7,0,6,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71969 : Forces 13 101 10 [1,3,9,7,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step71970 : Forces 13 101 10 [1,3,0,7,9,6,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step71971 : Forces 13 101 10 [1,3,0,7,0,6,9,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step205510 : Forces 13 101 12 [1,3,0,7,0,6,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205511 : Forces 13 101 12 [1,3,11,7,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296522 : Forces 13 101 13 [1,3,0,7,11,6,0,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296523 : Forces 13 101 13 [1,3,12,7,11,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296524 : Forces 13 101 13 [1,3,0,7,11,6,12,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296525 : Forces 13 101 13 [1,3,0,7,11,6,0,9,12,5,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205512 : Forces 13 101 12 [1,3,0,7,11,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296524⟩, True.intro⟩, step296525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296526 : Forces 13 101 13 [1,3,0,7,0,6,11,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296527 : Forces 13 101 13 [1,3,12,7,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416436 : Forces 13 101 15 [1,3,0,7,12,6,11,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416437 : Forces 13 101 15 [1,3,14,7,12,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step416438 : Forces 13 101 15 [1,3,0,7,12,6,11,9,14,5,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step373796 : Forces 13 101 14 [1,3,0,7,12,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step416436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296528 : Forces 13 101 13 [1,3,0,7,12,6,11,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373796
  decide +kernel

theorem step296529 : Forces 13 101 13 [1,3,0,7,0,6,11,9,12,5,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205513 : Forces 13 101 12 [1,3,0,7,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296527⟩, True.intro⟩, step296528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296530 : Forces 13 101 13 [1,3,0,7,0,6,0,9,11,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296531 : Forces 13 101 13 [1,3,12,7,0,6,0,9,11,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296532 : Forces 13 101 13 [1,3,0,7,12,6,0,9,11,5,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step296533 : Forces 13 101 13 [1,3,0,7,0,6,12,9,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step205514 : Forces 13 101 12 [1,3,0,7,0,6,0,9,11,5,8,2] [] Required := by
  refine splitGap ?_ step296530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296531⟩, True.intro⟩, step296532⟩, True.intro⟩, step296533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130502 : Forces 13 101 11 [1,3,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step205510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205511⟩, True.intro⟩, step205512⟩, True.intro⟩, step205513⟩, True.intro⟩, step205514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71972 : Forces 13 101 10 [1,3,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130502
  decide +kernel

theorem step71973 : Forces 13 101 10 [1,3,0,7,0,6,0,0,9,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step33472 : Forces 13 101 9 [1,3,0,7,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step71968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71969⟩, True.intro⟩, step71970⟩, True.intro⟩, step71971⟩, step71972⟩, step71973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14725 : Forces 13 101 8 [1,3,0,7,0,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33467⟩, True.intro⟩, step33468⟩, True.intro⟩, step33469⟩, step33470⟩, step33471⟩, True.intro⟩, step33472⟩, True.intro⟩
  decide +kernel

end Pure13L101
