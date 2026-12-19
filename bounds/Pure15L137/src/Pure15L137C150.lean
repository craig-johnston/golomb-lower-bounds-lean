import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5498 : Forces 15 137 11 [1,3,0,8,0,0,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a9a2394834518828c2),(2,p 0x1d5d729282689e314824418820c2),(2,p 0x5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5499 : Forces 15 137 11 [1,3,10,8,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step12528 : Forces 15 137 12 [1,3,0,8,10,0,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12529 : Forces 15 137 12 [1,3,11,8,10,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12530 : Forces 15 137 12 [1,3,0,8,10,11,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(111,p 0x75d74c4a0a94730939441c834618830c2),(556,p 0x75d64b4a0a92730839441c834618830c2),(222,p 0x75d5cb4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step12531 : Forces 15 137 12 [1,3,0,8,10,0,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 40 [(3,p 0x75d5cb4a0524e4c831441882c518828c2),(1,p 0x75954a4a04a4e44731431882c518828c2),(4,p 0xbaa992940631818c6)] ?_
  decide +kernel

theorem step22746 : Forces 15 137 13 [1,3,0,8,10,0,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step22747 : Forces 15 137 13 [1,3,12,8,10,0,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22748 : Forces 15 137 13 [1,3,0,8,10,12,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step22749 : Forces 15 137 13 [1,3,0,8,10,0,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step31477 : Forces 15 137 14 [1,3,0,8,10,0,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31478 : Forces 15 137 14 [1,3,13,8,10,0,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31479 : Forces 15 137 14 [1,3,0,8,10,13,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step31480 : Forces 15 137 14 [1,3,0,8,10,0,13,6,11,12,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step31481 : Forces 15 137 14 [1,3,0,8,10,0,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step22750 : Forces 15 137 13 [1,3,0,8,10,0,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31478⟩, True.intro⟩, True.intro⟩, step31479⟩, step31480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22751 : Forces 15 137 13 [1,3,0,8,10,0,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step12532 : Forces 15 137 12 [1,3,0,8,10,0,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22747⟩, True.intro⟩, True.intro⟩, step22748⟩, step22749⟩, True.intro⟩, True.intro⟩, step22750⟩, step22751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22752 : Forces 15 137 13 [1,3,0,8,10,0,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step22753 : Forces 15 137 13 [1,3,12,8,10,0,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22754 : Forces 15 137 13 [1,3,0,8,10,12,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22755 : Forces 15 137 13 [1,3,0,8,10,0,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step22756 : Forces 15 137 13 [1,3,0,8,10,0,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step22757 : Forces 15 137 13 [1,3,0,8,10,0,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12533 : Forces 15 137 12 [1,3,0,8,10,0,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22753⟩, True.intro⟩, True.intro⟩, step22754⟩, step22755⟩, True.intro⟩, step22756⟩, True.intro⟩, step22757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12534 : Forces 15 137 12 [1,3,0,8,10,0,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ab9694134c831439882c518828c2)] ?_
  decide +kernel

theorem step5500 : Forces 15 137 11 [1,3,0,8,10,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12529⟩, True.intro⟩, True.intro⟩, step12530⟩, step12531⟩, True.intro⟩, step12532⟩, step12533⟩, step12534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12535 : Forces 15 137 12 [1,3,0,8,0,10,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12536 : Forces 15 137 12 [1,3,11,8,0,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12537 : Forces 15 137 12 [1,3,0,8,11,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(111,p 0x75d74c4a0a94730939441c834618830c2),(556,p 0x75d64b4a0a92730839441c834618830c2),(222,p 0x75d5cb4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step12538 : Forces 15 137 12 [1,3,0,8,0,10,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step22758 : Forces 15 137 13 [1,3,0,8,0,10,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step22759 : Forces 15 137 13 [1,3,12,8,0,10,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22760 : Forces 15 137 13 [1,3,0,8,12,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3ae9ca48c520a94730939441c834618830c2),(186,p 0x3ae98a48b520a94730939441c834618830c2),(555,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step22761 : Forces 15 137 13 [1,3,0,8,0,10,12,6,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step31482 : Forces 15 137 14 [1,3,0,8,0,10,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31483 : Forces 15 137 14 [1,3,13,8,0,10,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31484 : Forces 15 137 14 [1,3,0,8,13,10,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step31485 : Forces 15 137 14 [1,3,0,8,0,10,13,6,11,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31486 : Forces 15 137 14 [1,3,0,8,0,10,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step22762 : Forces 15 137 13 [1,3,0,8,0,10,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31483⟩, True.intro⟩, step31484⟩, True.intro⟩, step31485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22763 : Forces 15 137 13 [1,3,0,8,0,10,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12539 : Forces 15 137 12 [1,3,0,8,0,10,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22759⟩, True.intro⟩, step22760⟩, True.intro⟩, step22761⟩, True.intro⟩, True.intro⟩, step22762⟩, step22763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22764 : Forces 15 137 13 [1,3,0,8,0,10,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22765 : Forces 15 137 13 [1,3,12,8,0,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22766 : Forces 15 137 13 [1,3,0,8,12,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step22767 : Forces 15 137 13 [1,3,0,8,0,10,12,6,0,11,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d464b4a0524e29262241482c518828c2),(953,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step31487 : Forces 15 137 14 [1,3,0,8,0,10,0,6,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31488 : Forces 15 137 14 [1,3,13,8,0,10,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31489 : Forces 15 137 14 [1,3,0,8,13,10,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step31490 : Forces 15 137 14 [1,3,0,8,0,10,13,6,12,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31491 : Forces 15 137 14 [1,3,0,8,0,10,0,6,12,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step22768 : Forces 15 137 13 [1,3,0,8,0,10,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31488⟩, True.intro⟩, step31489⟩, True.intro⟩, step31490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22769 : Forces 15 137 13 [1,3,0,8,0,10,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12540 : Forces 15 137 12 [1,3,0,8,0,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22765⟩, True.intro⟩, step22766⟩, True.intro⟩, step22767⟩, True.intro⟩, step22768⟩, True.intro⟩, step22769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12541 : Forces 15 137 12 [1,3,0,8,0,10,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x32a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5501 : Forces 15 137 11 [1,3,0,8,0,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12536⟩, True.intro⟩, step12537⟩, True.intro⟩, step12538⟩, True.intro⟩, step12539⟩, step12540⟩, step12541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5502 : Forces 15 137 11 [1,3,0,8,0,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step5503 : Forces 15 137 11 [1,3,0,8,0,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step12542 : Forces 15 137 12 [1,3,0,8,0,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step12543 : Forces 15 137 12 [1,3,11,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step22770 : Forces 15 137 13 [1,3,0,8,11,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step22771 : Forces 15 137 13 [1,3,12,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31492 : Forces 15 137 14 [1,3,0,8,11,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31493 : Forces 15 137 14 [1,3,13,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31494 : Forces 15 137 14 [1,3,0,8,11,12,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step31495 : Forces 15 137 14 [1,3,0,8,11,12,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step31496 : Forces 15 137 14 [1,3,0,8,11,12,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22772 : Forces 15 137 13 [1,3,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31494⟩, True.intro⟩, step31495⟩, True.intro⟩, step31496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22773 : Forces 15 137 13 [1,3,0,8,11,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31497 : Forces 15 137 14 [1,3,0,8,11,0,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31498 : Forces 15 137 14 [1,3,13,8,11,0,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39380 : Forces 15 137 16 [1,3,0,8,11,13,0,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39381 : Forces 15 137 16 [1,3,15,8,11,13,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39382 : Forces 15 137 16 [1,3,0,8,11,13,15,6,12,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 10 28 ?_
  decide +kernel

theorem step39383 : Forces 15 137 16 [1,3,0,8,11,13,0,6,12,10,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36674 : Forces 15 137 15 [1,3,0,8,11,13,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31499 : Forces 15 137 14 [1,3,0,8,11,13,0,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36674
  decide +kernel

theorem step31500 : Forces 15 137 14 [1,3,0,8,11,0,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step31501 : Forces 15 137 14 [1,3,0,8,11,0,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step22774 : Forces 15 137 13 [1,3,0,8,11,0,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31498⟩, True.intro⟩, True.intro⟩, step31499⟩, step31500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22775 : Forces 15 137 13 [1,3,0,8,11,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step12544 : Forces 15 137 12 [1,3,0,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22771⟩, True.intro⟩, True.intro⟩, step22772⟩, step22773⟩, True.intro⟩, step22774⟩, True.intro⟩, step22775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22776 : Forces 15 137 13 [1,3,0,8,0,11,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22777 : Forces 15 137 13 [1,3,12,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31502 : Forces 15 137 14 [1,3,0,8,12,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31503 : Forces 15 137 14 [1,3,13,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31504 : Forces 15 137 14 [1,3,0,8,12,11,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step31505 : Forces 15 137 14 [1,3,0,8,12,11,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step31506 : Forces 15 137 14 [1,3,0,8,12,11,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22778 : Forces 15 137 13 [1,3,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31504⟩, True.intro⟩, step31505⟩, True.intro⟩, step31506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31507 : Forces 15 137 14 [1,3,0,8,0,11,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31508 : Forces 15 137 14 [1,3,13,8,0,11,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31509 : Forces 15 137 14 [1,3,0,8,13,11,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c96940a49c4a4c34518828c2),(1,p 0x74e5a8b94940a49c4a4c34518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step31510 : Forces 15 137 14 [1,3,0,8,0,11,12,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31511 : Forces 15 137 14 [1,3,0,8,0,11,12,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step22779 : Forces 15 137 13 [1,3,0,8,0,11,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31508⟩, True.intro⟩, step31509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31510⟩, True.intro⟩, step31511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31512 : Forces 15 137 14 [1,3,0,8,0,11,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31513 : Forces 15 137 14 [1,3,13,8,0,11,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39384 : Forces 15 137 16 [1,3,0,8,13,11,0,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39385 : Forces 15 137 16 [1,3,15,8,13,11,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39386 : Forces 15 137 16 [1,3,0,8,13,11,15,6,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step39387 : Forces 15 137 16 [1,3,0,8,13,11,0,6,12,10,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36675 : Forces 15 137 15 [1,3,0,8,13,11,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31514 : Forces 15 137 14 [1,3,0,8,13,11,0,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36675
  decide +kernel

theorem step39388 : Forces 15 137 16 [1,3,0,8,0,11,13,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39389 : Forces 15 137 16 [1,3,15,8,0,11,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step42250 : Forces 15 137 18 [1,3,0,8,15,11,13,6,12,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42251 : Forces 15 137 18 [1,3,17,8,15,11,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step42252 : Forces 15 137 18 [1,3,0,8,15,11,13,6,12,10,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step41165 : Forces 15 137 17 [1,3,0,8,15,11,13,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39390 : Forces 15 137 16 [1,3,0,8,15,11,13,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41165
  decide +kernel

theorem step39391 : Forces 15 137 16 [1,3,0,8,0,11,13,6,12,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36676 : Forces 15 137 15 [1,3,0,8,0,11,13,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39389⟩, True.intro⟩, step39390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31515 : Forces 15 137 14 [1,3,0,8,0,11,13,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36676
  decide +kernel

theorem step31516 : Forces 15 137 14 [1,3,0,8,0,11,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step22780 : Forces 15 137 13 [1,3,0,8,0,11,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31513⟩, True.intro⟩, step31514⟩, True.intro⟩, step31515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22781 : Forces 15 137 13 [1,3,0,8,0,11,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12545 : Forces 15 137 12 [1,3,0,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22777⟩, True.intro⟩, step22778⟩, True.intro⟩, step22779⟩, True.intro⟩, step22780⟩, True.intro⟩, step22781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22782 : Forces 15 137 13 [1,3,0,8,0,0,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step22783 : Forces 15 137 13 [1,3,12,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22784 : Forces 15 137 13 [1,3,0,8,12,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31517 : Forces 15 137 14 [1,3,0,8,0,12,11,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31518 : Forces 15 137 14 [1,3,13,8,0,12,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31519 : Forces 15 137 14 [1,3,0,8,13,12,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c96940a49c4a4c34518828c2),(1,p 0x74e5a8b94940a49c4a4c34518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step31520 : Forces 15 137 14 [1,3,0,8,0,12,11,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step31521 : Forces 15 137 14 [1,3,0,8,0,12,11,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step22785 : Forces 15 137 13 [1,3,0,8,0,12,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31518⟩, True.intro⟩, step31519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31520⟩, True.intro⟩, step31521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31522 : Forces 15 137 14 [1,3,0,8,0,0,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step31523 : Forces 15 137 14 [1,3,13,8,0,0,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31524 : Forces 15 137 14 [1,3,0,8,13,0,11,6,12,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step39392 : Forces 15 137 16 [1,3,0,8,0,13,11,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39393 : Forces 15 137 16 [1,3,15,8,0,13,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39394 : Forces 15 137 16 [1,3,0,8,15,13,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 28 ?_
  decide +kernel

theorem step39395 : Forces 15 137 16 [1,3,0,8,0,13,11,6,12,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step36677 : Forces 15 137 15 [1,3,0,8,0,13,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39393⟩, True.intro⟩, step39394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31525 : Forces 15 137 14 [1,3,0,8,0,13,11,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36677
  decide +kernel

theorem step31526 : Forces 15 137 14 [1,3,0,8,0,0,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step22786 : Forces 15 137 13 [1,3,0,8,0,0,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31523⟩, True.intro⟩, step31524⟩, step31525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22787 : Forces 15 137 13 [1,3,0,8,0,0,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step12546 : Forces 15 137 12 [1,3,0,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22783⟩, True.intro⟩, step22784⟩, step22785⟩, True.intro⟩, True.intro⟩, step22786⟩, True.intro⟩, step22787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22788 : Forces 15 137 13 [1,3,0,8,0,0,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step22789 : Forces 15 137 13 [1,3,12,8,0,0,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31527 : Forces 15 137 14 [1,3,0,8,12,0,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31528 : Forces 15 137 14 [1,3,13,8,12,0,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39396 : Forces 15 137 16 [1,3,0,8,12,13,0,6,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39397 : Forces 15 137 16 [1,3,15,8,12,13,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step39398 : Forces 15 137 16 [1,3,0,8,12,13,15,6,11,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39399 : Forces 15 137 16 [1,3,0,8,12,13,0,6,11,10,15,9,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step36678 : Forces 15 137 15 [1,3,0,8,12,13,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31529 : Forces 15 137 14 [1,3,0,8,12,13,0,6,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36678
  decide +kernel

theorem step31530 : Forces 15 137 14 [1,3,0,8,12,0,13,6,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31531 : Forces 15 137 14 [1,3,0,8,12,0,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step22790 : Forces 15 137 13 [1,3,0,8,12,0,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31528⟩, True.intro⟩, True.intro⟩, step31529⟩, step31530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31532 : Forces 15 137 14 [1,3,0,8,0,12,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31533 : Forces 15 137 14 [1,3,13,8,0,12,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31534 : Forces 15 137 14 [1,3,0,8,13,12,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step39400 : Forces 15 137 16 [1,3,0,8,0,12,13,6,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39401 : Forces 15 137 16 [1,3,15,8,0,12,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step39402 : Forces 15 137 16 [1,3,0,8,15,12,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step39403 : Forces 15 137 16 [1,3,0,8,0,12,13,6,11,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36679 : Forces 15 137 15 [1,3,0,8,0,12,13,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39401⟩, True.intro⟩, step39402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31535 : Forces 15 137 14 [1,3,0,8,0,12,13,6,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36679
  decide +kernel

theorem step31536 : Forces 15 137 14 [1,3,0,8,0,12,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step22791 : Forces 15 137 13 [1,3,0,8,0,12,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31533⟩, True.intro⟩, step31534⟩, True.intro⟩, step31535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31537 : Forces 15 137 14 [1,3,0,8,0,0,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step31538 : Forces 15 137 14 [1,3,13,8,0,0,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31539 : Forces 15 137 14 [1,3,0,8,13,0,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step39404 : Forces 15 137 16 [1,3,0,8,0,13,12,6,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39405 : Forces 15 137 16 [1,3,15,8,0,13,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step42554 : Forces 15 137 20 [1,3,0,8,15,13,12,6,11,10,0,9,5,2] [19] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42555 : Forces 15 137 20 [1,3,19,8,15,13,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step42556 : Forces 15 137 20 [1,3,0,8,15,13,12,6,11,10,19,9,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step42482 : Forces 15 137 19 [1,3,0,8,15,13,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42253 : Forces 15 137 18 [1,3,0,8,15,13,12,6,11,10,0,9,5,2] [] Required := by
  refine advance 6 8 ?_ step42482
  decide +kernel

theorem step41166 : Forces 15 137 17 [1,3,0,8,15,13,12,6,11,10,0,9,5,2] [] Required := by
  refine advance 7 9 ?_ step42253
  decide +kernel

theorem step39406 : Forces 15 137 16 [1,3,0,8,15,13,12,6,11,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41166
  decide +kernel

theorem step39407 : Forces 15 137 16 [1,3,0,8,0,13,12,6,11,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36680 : Forces 15 137 15 [1,3,0,8,0,13,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39405⟩, True.intro⟩, step39406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31540 : Forces 15 137 14 [1,3,0,8,0,13,12,6,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36680
  decide +kernel

theorem step31541 : Forces 15 137 14 [1,3,0,8,0,0,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step22792 : Forces 15 137 13 [1,3,0,8,0,0,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31538⟩, True.intro⟩, step31539⟩, step31540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22793 : Forces 15 137 13 [1,3,0,8,0,0,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step12547 : Forces 15 137 12 [1,3,0,8,0,0,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22789⟩, True.intro⟩, step22790⟩, step22791⟩, step22792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12548 : Forces 15 137 12 [1,3,0,8,0,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5504 : Forces 15 137 11 [1,3,0,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12543⟩, True.intro⟩, step12544⟩, step12545⟩, step12546⟩, True.intro⟩, step12547⟩, True.intro⟩, step12548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5505 : Forces 15 137 11 [1,3,0,8,0,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x7592d282a9a2394834518828c2),(1,p 0x5d729282689e314824418820c2)] ?_
  decide +kernel

theorem step2444 : Forces 15 137 10 [1,3,0,8,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5499⟩, True.intro⟩, step5500⟩, step5501⟩, step5502⟩, True.intro⟩, step5503⟩, step5504⟩, step5505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2445 : Forces 15 137 10 [1,3,0,0,8,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a990628f34518828c2),(2,p 0x75d5d729282688e628d24418820c2),(2,p 0x75755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step2446 : Forces 15 137 10 [1,3,9,0,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x3aebac9694154c931478c41862083102),(164,p 0x3aebab9694154c831468c41852082902),(164,p 0x3aebab9694154c831468a41852082902),(164,p 0x3aeb6b9694154c831468a41852082902),(328,p 0x3aeb2b94941344831468a41852082902),(327,p 0x3abaaa9294113463142108),(820,p 0x195d525291e318c)] ?_
  decide +kernel

theorem step2447 : Forces 15 137 10 [1,3,0,9,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(190,p 0x3aebac9694154c9314418834618830c2),(316,p 0x3aebac9694154c8314398834518828c2),(380,p 0x3aebab9694154c831439882c518828c2),(127,p 0x3aeaea94941344731431882c518828c2),(126,p 0x318c2a4a52),(570,p 0xc6304a52)] ?_
  decide +kernel

end Pure15L137
