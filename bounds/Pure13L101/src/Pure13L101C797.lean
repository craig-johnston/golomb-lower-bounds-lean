import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31849 : Forces 13 101 9 [1,3,0,5,0,0,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step31850 : Forces 13 101 9 [1,3,8,5,0,0,0,0,6,7,0,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step31851 : Forces 13 101 9 [1,3,0,5,8,0,0,0,6,7,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step67591 : Forces 13 101 10 [1,3,0,5,0,8,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67592 : Forces 13 101 10 [1,3,9,5,0,8,0,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step123575 : Forces 13 101 11 [1,3,0,5,9,8,0,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step123576 : Forces 13 101 11 [1,3,10,5,9,8,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step197252 : Forces 13 101 12 [1,3,0,5,9,8,10,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197253 : Forces 13 101 12 [1,3,11,5,9,8,10,0,6,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step197254 : Forces 13 101 12 [1,3,0,5,9,8,10,11,6,7,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197255 : Forces 13 101 12 [1,3,0,5,9,8,10,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step123577 : Forces 13 101 11 [1,3,0,5,9,8,10,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step197252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197254⟩, True.intro⟩, True.intro⟩, step197255⟩, True.intro⟩
  decide +kernel

theorem step123578 : Forces 13 101 11 [1,3,0,5,9,8,0,10,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a0a92730739439c82c518828c2)] ?_
  decide +kernel

theorem step123579 : Forces 13 101 11 [1,3,0,5,9,8,0,0,6,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step67593 : Forces 13 101 10 [1,3,0,5,9,8,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step123575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123577⟩, step123578⟩, True.intro⟩, True.intro⟩, step123579⟩, True.intro⟩
  decide +kernel

theorem step67594 : Forces 13 101 10 [1,3,0,5,0,8,9,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67595 : Forces 13 101 10 [1,3,0,5,0,8,0,9,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e61e39482c518828c2)] ?_
  decide +kernel

theorem step123580 : Forces 13 101 11 [1,3,0,5,0,8,0,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123581 : Forces 13 101 11 [1,3,10,5,0,8,0,0,6,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123582 : Forces 13 101 11 [1,3,0,5,10,8,0,0,6,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step123583 : Forces 13 101 11 [1,3,0,5,0,8,10,0,6,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step123584 : Forces 13 101 11 [1,3,0,5,0,8,0,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67596 : Forces 13 101 10 [1,3,0,5,0,8,0,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step123580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123581⟩, True.intro⟩, step123582⟩, True.intro⟩, step123583⟩, step123584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31852 : Forces 13 101 9 [1,3,0,5,0,8,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step67591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67592⟩, True.intro⟩, step67593⟩, True.intro⟩, step67594⟩, step67595⟩, True.intro⟩, True.intro⟩, step67596⟩, True.intro⟩
  decide +kernel

theorem step67597 : Forces 13 101 10 [1,3,0,5,0,0,8,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67598 : Forces 13 101 10 [1,3,9,5,0,0,8,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step123585 : Forces 13 101 11 [1,3,0,5,9,0,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123586 : Forces 13 101 11 [1,3,10,5,9,0,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step197256 : Forces 13 101 12 [1,3,0,5,9,10,8,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197257 : Forces 13 101 12 [1,3,11,5,9,10,8,0,6,7,0,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step197258 : Forces 13 101 12 [1,3,0,5,9,10,8,11,6,7,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step197259 : Forces 13 101 12 [1,3,0,5,9,10,8,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step123587 : Forces 13 101 11 [1,3,0,5,9,10,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step197256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197258⟩, True.intro⟩, True.intro⟩, step197259⟩, True.intro⟩
  decide +kernel

theorem step123588 : Forces 13 101 11 [1,3,0,5,9,0,8,10,6,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197260 : Forces 13 101 12 [1,3,0,5,9,0,8,0,6,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197261 : Forces 13 101 12 [1,3,11,5,9,0,8,0,6,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197262 : Forces 13 101 12 [1,3,0,5,9,11,8,0,6,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step197263 : Forces 13 101 12 [1,3,0,5,9,0,8,11,6,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123589 : Forces 13 101 11 [1,3,0,5,9,0,8,0,6,7,10,2] [] Required := by
  refine splitGap ?_ step197260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197261⟩, True.intro⟩, True.intro⟩, step197262⟩, True.intro⟩, step197263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67599 : Forces 13 101 10 [1,3,0,5,9,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step123585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123586⟩, True.intro⟩, True.intro⟩, step123587⟩, True.intro⟩, step123588⟩, True.intro⟩, True.intro⟩, step123589⟩, True.intro⟩
  decide +kernel

theorem step67600 : Forces 13 101 10 [1,3,0,5,0,9,8,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67601 : Forces 13 101 10 [1,3,0,5,0,0,8,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123590 : Forces 13 101 11 [1,3,0,5,0,0,8,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123591 : Forces 13 101 11 [1,3,10,5,0,0,8,0,6,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step286698 : Forces 13 101 13 [1,3,0,5,10,0,8,0,6,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286699 : Forces 13 101 13 [1,3,12,5,10,0,8,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step286700 : Forces 13 101 13 [1,3,0,5,10,12,8,0,6,7,9,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step286701 : Forces 13 101 13 [1,3,0,5,10,0,8,12,6,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step197264 : Forces 13 101 12 [1,3,0,5,10,0,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step286698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286699⟩, True.intro⟩, True.intro⟩, step286700⟩, True.intro⟩, step286701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123592 : Forces 13 101 11 [1,3,0,5,10,0,8,0,6,7,9,2] [] Required := by
  refine advance 10 12 ?_ step197264
  decide +kernel

theorem step123593 : Forces 13 101 11 [1,3,0,5,0,10,8,0,6,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step123594 : Forces 13 101 11 [1,3,0,5,0,0,8,10,6,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step67602 : Forces 13 101 10 [1,3,0,5,0,0,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step123590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123591⟩, True.intro⟩, step123592⟩, step123593⟩, True.intro⟩, step123594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31853 : Forces 13 101 9 [1,3,0,5,0,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step67597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67598⟩, True.intro⟩, step67599⟩, step67600⟩, True.intro⟩, step67601⟩, True.intro⟩, True.intro⟩, step67602⟩, True.intro⟩
  decide +kernel

theorem step31854 : Forces 13 101 9 [1,3,0,5,0,0,0,8,6,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step67603 : Forces 13 101 10 [1,3,0,5,0,0,0,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step67604 : Forces 13 101 10 [1,3,9,5,0,0,0,0,6,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step67605 : Forces 13 101 10 [1,3,0,5,9,0,0,0,6,7,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x5533c7314318824418820c2),(1666,p 0x89e318c)] ?_
  decide +kernel

theorem step197265 : Forces 13 101 12 [1,3,0,5,0,9,0,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197266 : Forces 13 101 12 [1,3,11,5,0,9,0,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286702 : Forces 13 101 13 [1,3,0,5,11,9,0,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step286703 : Forces 13 101 13 [1,3,12,5,11,9,0,0,6,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286704 : Forces 13 101 13 [1,3,0,5,11,9,12,0,6,7,8,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step286705 : Forces 13 101 13 [1,3,0,5,11,9,0,12,6,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step197267 : Forces 13 101 12 [1,3,0,5,11,9,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step286702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286704⟩, step286705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286706 : Forces 13 101 13 [1,3,0,5,0,9,11,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286707 : Forces 13 101 13 [1,3,12,5,0,9,11,0,6,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286708 : Forces 13 101 13 [1,3,0,5,12,9,11,0,6,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286709 : Forces 13 101 13 [1,3,0,5,0,9,11,12,6,7,8,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step197268 : Forces 13 101 12 [1,3,0,5,0,9,11,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step286706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286707⟩, True.intro⟩, step286708⟩, True.intro⟩, True.intro⟩, step286709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197269 : Forces 13 101 12 [1,3,0,5,0,9,0,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123595 : Forces 13 101 11 [1,3,0,5,0,9,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step197265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197266⟩, True.intro⟩, step197267⟩, True.intro⟩, step197268⟩, step197269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67606 : Forces 13 101 10 [1,3,0,5,0,9,0,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step123595
  decide +kernel

theorem step67607 : Forces 13 101 10 [1,3,0,5,0,0,9,0,6,7,8,2] [] Required := by
  refine priced 10000 [(526,p 0x64a41c89e39482c418820c2),(1053,p 0x54941c79e314824418820c2),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step67608 : Forces 13 101 10 [1,3,0,5,0,0,0,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step31855 : Forces 13 101 9 [1,3,0,5,0,0,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step67603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67604⟩, True.intro⟩, step67605⟩, step67606⟩, step67607⟩, step67608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14369 : Forces 13 101 8 [1,3,0,5,0,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step31849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31850⟩, True.intro⟩, step31851⟩, step31852⟩, step31853⟩, step31854⟩, True.intro⟩, True.intro⟩, step31855⟩, True.intro⟩
  decide +kernel

end Pure13L101
