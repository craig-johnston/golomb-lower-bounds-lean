import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8801 : Forces 14 118 9 [1,4,0,0,3,0,0,0,0,6,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step8802 : Forces 14 118 9 [1,4,8,0,3,0,0,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(225,p 0xd9ab51b5d54c931478c41862083102),(337,p 0xd9ab51b55544831468a41852082902),(449,p 0xd9ab51755344831468a41852082902),(1573,p 0x2d6b2689e318c),(113,p 0x39ce)] ?_
  decide +kernel

theorem step8803 : Forces 14 118 9 [1,4,0,8,3,0,0,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(143,p 0xd9ab51b5d54c8314418834518828c2),(714,p 0xd9ab51b5d54c8314398834518828c2),(143,p 0xd9ab515551448314398834518828c2)] ?_
  decide +kernel

theorem step33778 : Forces 14 118 11 [1,4,0,0,3,8,0,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step33779 : Forces 14 118 11 [1,4,10,0,3,8,0,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd5a8daea92730939478c41862083102),(385,p 0x64b5a8aa239ce),(1154,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step33780 : Forces 14 118 11 [1,4,0,10,3,8,0,0,0,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daea92730839441c834518828c2),(527,p 0x6cd5a8daa990730839439c82c518828c2)] ?_
  decide +kernel

theorem step33781 : Forces 14 118 11 [1,4,0,0,3,8,10,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step111493 : Forces 14 118 13 [1,4,0,0,3,8,0,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step149767 : Forces 14 118 14 [1,4,12,0,3,8,0,10,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step149768 : Forces 14 118 14 [1,4,12,13,3,8,0,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step167797 : Forces 14 118 15 [1,4,12,0,3,8,13,10,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167798 : Forces 14 118 15 [1,4,12,14,3,8,13,10,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step167799 : Forces 14 118 15 [1,4,12,0,3,8,13,10,14,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step167800 : Forces 14 118 15 [1,4,12,0,3,8,13,10,0,6,14,7,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step149769 : Forces 14 118 14 [1,4,12,0,3,8,13,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step167797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167799⟩, True.intro⟩, step167800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149770 : Forces 14 118 14 [1,4,12,0,3,8,0,10,13,6,0,7,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0b94730a39478c41862083102),(416,p 0x1b356a1ab48b5a0a92730839478c41852082902)] ?_
  decide +kernel

theorem step149771 : Forces 14 118 14 [1,4,12,0,3,8,0,10,0,6,13,7,2] [] Required := by
  refine priced 9998 [(177,p 0x6cd4a0a94730939478c41862083102),(442,p 0x6cb4a0a90730839478c41862083102),(974,p 0x5494a088e73073942908)] ?_
  decide +kernel

theorem step111494 : Forces 14 118 13 [1,4,12,0,3,8,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step149767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149768⟩, True.intro⟩, True.intro⟩, step149769⟩, True.intro⟩, step149770⟩, True.intro⟩, step149771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111495 : Forces 14 118 13 [1,4,0,12,3,8,0,10,0,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x366ad46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step149772 : Forces 14 118 14 [1,4,0,0,3,8,12,10,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167801 : Forces 14 118 15 [1,4,13,0,3,8,12,10,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167802 : Forces 14 118 15 [1,4,13,14,3,8,12,10,0,6,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step167803 : Forces 14 118 15 [1,4,13,0,3,8,12,10,14,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step167804 : Forces 14 118 15 [1,4,13,0,3,8,12,10,0,6,14,7,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step149773 : Forces 14 118 14 [1,4,13,0,3,8,12,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step167801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167803⟩, True.intro⟩, step167804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149774 : Forces 14 118 14 [1,4,0,13,3,8,12,10,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0xd9ab51b352816938a498524a34618830c2),(32,p 0xd9ab51b312816938a498524a34618830c2),(21,p 0xd9ab51b312816938a498524a34618828c2),(9,p 0x6cd5a8d98940a49c524c34618828c2),(22,p 0x6cd5a8d96940a49c524c34618828c2),(9,p 0x6cd5a8d96940a49c4a4c34618828c2),(459,p 0x6cd5a8d96940a49c4a4c34518828c2),(31,p 0x6cd5a8d94940a49c4a4c34518828c2),(70,p 0x366ad45ca4a0524e2c518828c2),(237,p 0x366ad454a4a04a4e24418820c2),(343,p 0x1b356a2a525024418818c2),(57,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step149775 : Forces 14 118 14 [1,4,0,0,3,8,12,10,13,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step149776 : Forces 14 118 14 [1,4,0,0,3,8,12,10,0,6,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step111496 : Forces 14 118 13 [1,4,0,0,3,8,12,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step149772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149773⟩, step149774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149775⟩, True.intro⟩, step149776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111497 : Forces 14 118 13 [1,4,0,0,3,8,0,10,12,6,0,7,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41728e614728f34618830c2),(416,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step111498 : Forces 14 118 13 [1,4,0,0,3,8,0,10,0,6,12,7,2] [] Required := by
  refine priced 10005 [(556,p 0xd96941524e610728f34618830c2),(555,p 0xa9494111ce60e728d1c318818c2),(556,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step64579 : Forces 14 118 12 [1,4,0,0,3,8,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111494⟩, step111495⟩, True.intro⟩, True.intro⟩, step111496⟩, True.intro⟩, step111497⟩, True.intro⟩, step111498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33782 : Forces 14 118 11 [1,4,0,0,3,8,0,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step64579
  decide +kernel

theorem step33783 : Forces 14 118 11 [1,4,0,0,3,8,0,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(199,p 0x6cd5a86ad26d728e614728f34618830c2),(662,p 0x6cd5a86ad25d524e610728f34518828c2),(66,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(331,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step33784 : Forces 14 118 11 [1,4,0,0,3,8,0,0,0,6,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xaa688e730d1c318818c2)] ?_
  decide +kernel

theorem step17978 : Forces 14 118 10 [1,4,0,0,3,8,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step33778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33779⟩, step33780⟩, True.intro⟩, True.intro⟩, step33781⟩, step33782⟩, step33783⟩, True.intro⟩, step33784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8804 : Forces 14 118 9 [1,4,0,0,3,8,0,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step17978
  decide +kernel

theorem step33785 : Forces 14 118 11 [1,4,0,0,3,0,8,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64580 : Forces 14 118 12 [1,4,10,0,3,0,8,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step64581 : Forces 14 118 12 [1,4,10,11,3,0,8,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64582 : Forces 14 118 12 [1,4,10,0,3,11,8,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111499 : Forces 14 118 13 [1,4,10,0,3,0,8,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111500 : Forces 14 118 13 [1,4,10,12,3,0,8,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111501 : Forces 14 118 13 [1,4,10,0,3,12,8,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111502 : Forces 14 118 13 [1,4,10,0,3,0,8,11,12,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902)] ?_
  decide +kernel

theorem step111503 : Forces 14 118 13 [1,4,10,0,3,0,8,11,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step64583 : Forces 14 118 12 [1,4,10,0,3,0,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111500⟩, True.intro⟩, step111501⟩, True.intro⟩, True.intro⟩, step111502⟩, True.intro⟩, step111503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64584 : Forces 14 118 12 [1,4,10,0,3,0,8,0,11,6,0,7,2] [] Required := by
  refine priced 10000 [(303,p 0x366ad435692e520e4c931478c41852082902),(152,p 0x366ad435692e520e4c831478c41852082902),(151,p 0x366ad435692e520e4c831478a41852082902),(152,p 0x366ad435692a520e4c831478a41852082902),(151,p 0x366ad435692a520e4c831468a41852082902),(303,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step64585 : Forces 14 118 12 [1,4,10,0,3,0,8,0,0,6,11,7,2] [] Required := by
  refine priced 9998 [(351,p 0xdae520e44831478a41852082902),(175,p 0xdae520e44831468a41852082902),(351,p 0xbaa4a0e44831468a41852082902),(877,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step33786 : Forces 14 118 11 [1,4,10,0,3,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step64580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64581⟩, True.intro⟩, step64582⟩, True.intro⟩, step64583⟩, step64584⟩, True.intro⟩, step64585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33787 : Forces 14 118 11 [1,4,0,10,3,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33788 : Forces 14 118 11 [1,4,0,0,3,10,8,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step64586 : Forces 14 118 12 [1,4,0,0,3,0,8,10,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111504 : Forces 14 118 13 [1,4,11,0,3,0,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111505 : Forces 14 118 13 [1,4,11,12,3,0,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111506 : Forces 14 118 13 [1,4,11,0,3,12,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111507 : Forces 14 118 13 [1,4,11,0,3,0,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step111508 : Forces 14 118 13 [1,4,11,0,3,0,8,10,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step64587 : Forces 14 118 12 [1,4,11,0,3,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111505⟩, True.intro⟩, step111506⟩, True.intro⟩, True.intro⟩, step111507⟩, True.intro⟩, step111508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64588 : Forces 14 118 12 [1,4,0,11,3,0,8,10,0,6,0,7,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111509 : Forces 14 118 13 [1,4,0,0,3,11,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149777 : Forces 14 118 14 [1,4,12,0,3,11,8,10,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149778 : Forces 14 118 14 [1,4,12,13,3,11,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step149779 : Forces 14 118 14 [1,4,12,0,3,11,8,10,13,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149780 : Forces 14 118 14 [1,4,12,0,3,11,8,10,0,6,13,7,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step111510 : Forces 14 118 13 [1,4,12,0,3,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step149777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149779⟩, True.intro⟩, step149780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111511 : Forces 14 118 13 [1,4,0,12,3,11,8,10,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step111512 : Forces 14 118 13 [1,4,0,0,3,11,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step111513 : Forces 14 118 13 [1,4,0,0,3,11,8,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step64589 : Forces 14 118 12 [1,4,0,0,3,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111510⟩, step111511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111512⟩, True.intro⟩, step111513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64590 : Forces 14 118 12 [1,4,0,0,3,0,8,10,11,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a90628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step64591 : Forces 14 118 12 [1,4,0,0,3,0,8,10,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step33789 : Forces 14 118 11 [1,4,0,0,3,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step64586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64587⟩, step64588⟩, True.intro⟩, step64589⟩, True.intro⟩, True.intro⟩, step64590⟩, True.intro⟩, step64591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33790 : Forces 14 118 11 [1,4,0,0,3,0,8,0,10,6,0,7,2] [] Required := by
  refine priced 10001 [(370,p 0x6cd5a86ad25ca41c992628f34518828c2),(186,p 0x6cd5a86ad25ca41c990628f34518828c2),(370,p 0x6cd5a86ad25ca41c990628f2c518828c2),(185,p 0x365ad444841c78e62891c318818c2)] ?_
  decide +kernel

theorem step33791 : Forces 14 118 11 [1,4,0,0,3,0,8,0,0,6,10,7,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17979 : Forces 14 118 10 [1,4,0,0,3,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step33785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33786⟩, step33787⟩, True.intro⟩, step33788⟩, True.intro⟩, step33789⟩, step33790⟩, True.intro⟩, step33791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8805 : Forces 14 118 9 [1,4,0,0,3,0,8,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step17979
  decide +kernel

theorem step33792 : Forces 14 118 11 [1,4,0,0,3,0,0,8,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step64592 : Forces 14 118 12 [1,4,10,0,3,0,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step64593 : Forces 14 118 12 [1,4,10,11,3,0,0,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64594 : Forces 14 118 12 [1,4,10,0,3,11,0,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111514 : Forces 14 118 13 [1,4,10,0,3,0,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111515 : Forces 14 118 13 [1,4,10,12,3,0,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111516 : Forces 14 118 13 [1,4,10,0,3,12,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111517 : Forces 14 118 13 [1,4,10,0,3,0,11,8,12,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902)] ?_
  decide +kernel

theorem step111518 : Forces 14 118 13 [1,4,10,0,3,0,11,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step64595 : Forces 14 118 12 [1,4,10,0,3,0,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111515⟩, True.intro⟩, step111516⟩, True.intro⟩, True.intro⟩, step111517⟩, True.intro⟩, step111518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64596 : Forces 14 118 12 [1,4,10,0,3,0,0,8,11,6,0,7,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step64597 : Forces 14 118 12 [1,4,10,0,3,0,0,8,0,6,11,7,2] [] Required := by
  refine priced 9998 [(571,p 0xd96941544831468c41852082902),(286,p 0xb94941344831468a41852082902),(857,p 0xa9294113c73142908)] ?_
  decide +kernel

theorem step33793 : Forces 14 118 11 [1,4,10,0,3,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step64592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64593⟩, True.intro⟩, step64594⟩, step64595⟩, True.intro⟩, step64596⟩, True.intro⟩, step64597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33794 : Forces 14 118 11 [1,4,0,10,3,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step64598 : Forces 14 118 12 [1,4,0,0,3,10,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111519 : Forces 14 118 13 [1,4,11,0,3,10,0,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step111520 : Forces 14 118 13 [1,4,11,12,3,10,0,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step167805 : Forces 14 118 15 [1,4,11,0,3,10,12,8,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167806 : Forces 14 118 15 [1,4,11,14,3,10,12,8,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step167807 : Forces 14 118 15 [1,4,11,0,3,10,12,8,14,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step167808 : Forces 14 118 15 [1,4,11,0,3,10,12,8,0,6,14,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step149781 : Forces 14 118 14 [1,4,11,0,3,10,12,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step167805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167807⟩, True.intro⟩, step167808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111521 : Forces 14 118 13 [1,4,11,0,3,10,12,8,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step149781
  decide +kernel

theorem step111522 : Forces 14 118 13 [1,4,11,0,3,10,0,8,12,6,0,7,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0b94730a39478c41862083102),(416,p 0x1b356a1ab48b5a0a92730839478c41852082902)] ?_
  decide +kernel

theorem step111523 : Forces 14 118 13 [1,4,11,0,3,10,0,8,0,6,12,7,2] [] Required := by
  refine priced 9998 [(581,p 0x6cb4a0a90730839468a41852082902),(349,p 0x5ca4a0890730839468a41852082902),(814,p 0x5494a088e73073942908)] ?_
  decide +kernel

theorem step64599 : Forces 14 118 12 [1,4,11,0,3,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111520⟩, True.intro⟩, True.intro⟩, step111521⟩, True.intro⟩, step111522⟩, True.intro⟩, step111523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64600 : Forces 14 118 12 [1,4,0,11,3,10,0,8,0,6,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step111524 : Forces 14 118 13 [1,4,0,0,3,10,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step167809 : Forces 14 118 15 [1,4,12,0,3,10,11,8,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167810 : Forces 14 118 15 [1,4,12,14,3,10,11,8,0,6,0,7,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step167811 : Forces 14 118 15 [1,4,12,0,3,10,11,8,14,6,0,7,2] [] Required := by
  refine priced 10002 [(606,p 0x1b356a1ab48d5a088e41862083102),(455,p 0x6cd5a82908)] ?_
  decide +kernel

theorem step167812 : Forces 14 118 15 [1,4,12,0,3,10,11,8,0,6,14,7,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step149782 : Forces 14 118 14 [1,4,12,0,3,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step167809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167811⟩, True.intro⟩, step167812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111525 : Forces 14 118 13 [1,4,12,0,3,10,11,8,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step149782
  decide +kernel

theorem step111526 : Forces 14 118 13 [1,4,0,12,3,10,11,8,0,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111527 : Forces 14 118 13 [1,4,0,0,3,10,11,8,12,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step111528 : Forces 14 118 13 [1,4,0,0,3,10,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step64601 : Forces 14 118 12 [1,4,0,0,3,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111525⟩, step111526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111527⟩, True.intro⟩, step111528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64602 : Forces 14 118 12 [1,4,0,0,3,10,0,8,11,6,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step64603 : Forces 14 118 12 [1,4,0,0,3,10,0,8,0,6,11,7,2] [] Required := by
  refine priced 9999 [(357,p 0xd9a941524e612729134618830c2),(238,p 0xb94941320e610728d2c518828c2),(476,p 0xa9294111ce60e728d1c318818c2),(715,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step33795 : Forces 14 118 11 [1,4,0,0,3,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step64598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64599⟩, step64600⟩, True.intro⟩, True.intro⟩, step64601⟩, True.intro⟩, step64602⟩, True.intro⟩, step64603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64604 : Forces 14 118 12 [1,4,0,0,3,0,10,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111529 : Forces 14 118 13 [1,4,11,0,3,0,10,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111530 : Forces 14 118 13 [1,4,11,12,3,0,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111531 : Forces 14 118 13 [1,4,11,0,3,12,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111532 : Forces 14 118 13 [1,4,11,0,3,0,10,8,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step111533 : Forces 14 118 13 [1,4,11,0,3,0,10,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step64605 : Forces 14 118 12 [1,4,11,0,3,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111530⟩, True.intro⟩, step111531⟩, True.intro⟩, True.intro⟩, step111532⟩, True.intro⟩, step111533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64606 : Forces 14 118 12 [1,4,0,11,3,0,10,8,0,6,0,7,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111534 : Forces 14 118 13 [1,4,0,0,3,11,10,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149783 : Forces 14 118 14 [1,4,12,0,3,11,10,8,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149784 : Forces 14 118 14 [1,4,12,13,3,11,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step149785 : Forces 14 118 14 [1,4,12,0,3,11,10,8,13,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149786 : Forces 14 118 14 [1,4,12,0,3,11,10,8,0,6,13,7,2] [] Required := by
  refine priced 10003 [(667,p 0xb94940949c68a41852082902),(2000,p 0x5494a02908)] ?_
  decide +kernel

theorem step111535 : Forces 14 118 13 [1,4,12,0,3,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step149783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149785⟩, True.intro⟩, step149786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111536 : Forces 14 118 13 [1,4,0,12,3,11,10,8,0,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step111537 : Forces 14 118 13 [1,4,0,0,3,11,10,8,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step111538 : Forces 14 118 13 [1,4,0,0,3,11,10,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step64607 : Forces 14 118 12 [1,4,0,0,3,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step111534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111535⟩, step111536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111537⟩, True.intro⟩, step111538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64608 : Forces 14 118 12 [1,4,0,0,3,0,10,8,11,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a90628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step64609 : Forces 14 118 12 [1,4,0,0,3,0,10,8,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step33796 : Forces 14 118 11 [1,4,0,0,3,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step64604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64605⟩, step64606⟩, True.intro⟩, step64607⟩, True.intro⟩, True.intro⟩, step64608⟩, True.intro⟩, step64609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33797 : Forces 14 118 11 [1,4,0,0,3,0,0,8,10,6,0,7,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33798 : Forces 14 118 11 [1,4,0,0,3,0,0,8,0,6,10,7,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step17980 : Forces 14 118 10 [1,4,0,0,3,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step33792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33793⟩, step33794⟩, True.intro⟩, step33795⟩, step33796⟩, True.intro⟩, step33797⟩, True.intro⟩, step33798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8806 : Forces 14 118 9 [1,4,0,0,3,0,0,8,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step17980
  decide +kernel

theorem step8807 : Forces 14 118 9 [1,4,0,0,3,0,0,0,8,6,0,7,2] [] Required := by
  refine priced 9999 [(98,p 0xd9ab50d5a4daea92628f34518828c2),(799,p 0xd9ab50d5a4baa990628f34518828c2),(65,p 0xd9ab50b5a4aa278e628b1c318818c2),(278,p 0x2d6b2279a318a1c318818c2)] ?_
  decide +kernel

theorem step8808 : Forces 14 118 9 [1,4,0,0,3,0,0,0,0,6,8,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36baa990628f34518828c2),(385,p 0x2a9a278e628b1c318818c2),(384,p 0x268a268c628b1c318818c2),(385,p 0x4210)] ?_
  decide +kernel

theorem step3665 : Forces 14 118 8 [1,4,0,0,3,0,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step8801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8802⟩, step8803⟩, True.intro⟩, step8804⟩, step8805⟩, step8806⟩, step8807⟩, True.intro⟩, step8808⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
