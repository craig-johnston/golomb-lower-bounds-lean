import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5765 : Forces 14 118 9 [1,2,0,0,0,7,0,0,6,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5766 : Forces 14 118 9 [1,2,8,0,0,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 9998 [(571,p 0xdb66a925d528e62278c41862083102),(429,p 0xdae52924d11ce61a48841842082102),(286,p 0xdaa52924d11ce61a2108),(143,p 0xdaa52924cf1ce61a2108),(142,p 0xcaa52924cf1ce6162108),(286,p 0x3252944cf1ce6162108),(429,p 0x2e529444739c294a)] ?_
  decide +kernel

theorem step23199 : Forces 14 118 11 [1,2,0,8,0,7,0,0,6,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23200 : Forces 14 118 11 [1,2,10,8,0,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0x32a94a4933c7398314a),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step23201 : Forces 14 118 11 [1,2,0,8,10,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43740 : Forces 14 118 12 [1,2,0,8,0,7,10,0,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43741 : Forces 14 118 12 [1,2,11,8,0,7,10,0,6,0,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43742 : Forces 14 118 12 [1,2,0,8,11,7,10,0,6,0,0,5,4] [] Required := by
  refine priced 10004 [(732,p 0x1b6cd524a948389418420a2c518828c2),(244,p 0x1b6cd524a928389418420a2c518828c2),(244,p 0x6d52949264a0e24418818c2),(487,p 0xb5ac4210)] ?_
  decide +kernel

theorem step43743 : Forces 14 118 12 [1,2,0,8,0,7,10,11,6,0,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step43744 : Forces 14 118 12 [1,2,0,8,0,7,10,0,6,11,0,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82760 : Forces 14 118 13 [1,2,0,8,0,7,10,0,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82761 : Forces 14 118 13 [1,2,12,8,0,7,10,0,6,0,11,5,4] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step82762 : Forces 14 118 13 [1,2,0,8,12,7,10,0,6,0,11,5,4] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step130874 : Forces 14 118 14 [1,2,0,8,0,7,10,12,6,0,11,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130875 : Forces 14 118 14 [1,2,13,8,0,7,10,12,6,0,11,5,4] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130876 : Forces 14 118 14 [1,2,0,8,13,7,10,12,6,0,11,5,4] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step130877 : Forces 14 118 14 [1,2,0,8,0,7,10,12,6,13,11,5,4] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step82763 : Forces 14 118 13 [1,2,0,8,0,7,10,12,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step130874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130875⟩, True.intro⟩, step130876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82764 : Forces 14 118 13 [1,2,0,8,0,7,10,0,6,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43745 : Forces 14 118 12 [1,2,0,8,0,7,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82761⟩, True.intro⟩, step82762⟩, True.intro⟩, True.intro⟩, step82763⟩, True.intro⟩, step82764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23202 : Forces 14 118 11 [1,2,0,8,0,7,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43741⟩, True.intro⟩, step43742⟩, True.intro⟩, True.intro⟩, step43743⟩, True.intro⟩, step43744⟩, step43745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43746 : Forces 14 118 12 [1,2,0,8,0,7,0,10,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43747 : Forces 14 118 12 [1,2,11,8,0,7,0,10,6,0,0,5,4] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa48b520a9473111ca40c51862883142),(953,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step43748 : Forces 14 118 12 [1,2,0,8,11,7,0,10,6,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step43749 : Forces 14 118 12 [1,2,0,8,0,7,11,10,6,0,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step43750 : Forces 14 118 12 [1,2,0,8,0,7,0,10,6,11,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b41524e622394834518828c2),(527,p 0x1b356a1ab49524e61e31482c518828c2)] ?_
  decide +kernel

theorem step43751 : Forces 14 118 12 [1,2,0,8,0,7,0,10,6,0,11,5,4] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step23203 : Forces 14 118 11 [1,2,0,8,0,7,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43747⟩, True.intro⟩, step43748⟩, True.intro⟩, step43749⟩, True.intro⟩, True.intro⟩, step43750⟩, step43751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23204 : Forces 14 118 11 [1,2,0,8,0,7,0,0,6,10,0,5,4] [] Required := by
  refine priced 10005 [(233,p 0x6cd5a86ad265528e626394834618828c2),(232,p 0x6cd5a86ad255524e62231482c518828c2),(349,p 0x6cd5a86ad255524e61e31482c518828c2),(233,p 0x6cd5a86ad255524e61e31482c518820c2),(116,p 0x16b5933c7398314a1c318818c2),(232,p 0x739c294a)] ?_
  decide +kernel

theorem step43752 : Forces 14 118 12 [1,2,0,8,0,7,0,0,6,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43753 : Forces 14 118 12 [1,2,11,8,0,7,0,0,6,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step43754 : Forces 14 118 12 [1,2,0,8,11,7,0,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step82765 : Forces 14 118 13 [1,2,0,8,0,7,11,0,6,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82766 : Forces 14 118 13 [1,2,12,8,0,7,11,0,6,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82767 : Forces 14 118 13 [1,2,0,8,12,7,11,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step82768 : Forces 14 118 13 [1,2,0,8,0,7,11,12,6,0,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82769 : Forces 14 118 13 [1,2,0,8,0,7,11,0,6,12,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step43755 : Forces 14 118 12 [1,2,0,8,0,7,11,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step82765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82766⟩, True.intro⟩, step82767⟩, True.intro⟩, True.intro⟩, step82768⟩, True.intro⟩, step82769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82770 : Forces 14 118 13 [1,2,0,8,0,7,0,11,6,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82771 : Forces 14 118 13 [1,2,12,8,0,7,0,11,6,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82772 : Forces 14 118 13 [1,2,0,8,12,7,0,11,6,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step82773 : Forces 14 118 13 [1,2,0,8,0,7,12,11,6,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82774 : Forces 14 118 13 [1,2,0,8,0,7,0,11,6,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43756 : Forces 14 118 12 [1,2,0,8,0,7,0,11,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step82770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82771⟩, True.intro⟩, step82772⟩, True.intro⟩, step82773⟩, True.intro⟩, True.intro⟩, step82774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43757 : Forces 14 118 12 [1,2,0,8,0,7,0,0,6,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23205 : Forces 14 118 11 [1,2,0,8,0,7,0,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step43752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43753⟩, True.intro⟩, step43754⟩, True.intro⟩, step43755⟩, step43756⟩, True.intro⟩, step43757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12464 : Forces 14 118 10 [1,2,0,8,0,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step23199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23200⟩, True.intro⟩, step23201⟩, True.intro⟩, step23202⟩, step23203⟩, True.intro⟩, step23204⟩, step23205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5767 : Forces 14 118 9 [1,2,0,8,0,7,0,0,6,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12464
  decide +kernel

theorem step5768 : Forces 14 118 9 [1,2,0,0,8,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(190,p 0xdb66a9265524e612728f34618830c2),(381,p 0xdb66a925d524e612728f34618830c2),(191,p 0xdb66a925d524e612728f2c518828c2),(190,p 0xdae52924d11ce60e728b1c318818c2),(286,p 0x6d729492688e73091c318818c2),(286,p 0x5ad6)] ?_
  decide +kernel

theorem step23206 : Forces 14 118 11 [1,2,0,0,0,7,8,0,6,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step23207 : Forces 14 118 11 [1,2,10,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(294,p 0x6db35492a520e25062278c41862083102),(588,p 0x6d72949264a0e21061e58841842082102),(589,p 0x32a94a49321071a2108),(1176,p 0xcaa52922108162108),(294,p 0xbaa52922108162108),(1177,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step43758 : Forces 14 118 12 [1,2,0,10,0,7,8,0,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43759 : Forces 14 118 12 [1,2,11,10,0,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step43760 : Forces 14 118 12 [1,2,0,10,11,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0x1b6cd524a948389418420a2c518828c2),(555,p 0x1b6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step43761 : Forces 14 118 12 [1,2,0,10,0,7,8,11,6,0,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step43762 : Forces 14 118 12 [1,2,0,10,0,7,8,0,6,11,0,5,4] [] Required := by
  refine priced 10003 [(233,p 0x366ad435692e520e290622394834618830c2),(232,p 0x366ad435692e520e250622394834518828c2),(233,p 0x366ad435692a520e25061e39482c518828c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step82775 : Forces 14 118 13 [1,2,0,10,0,7,8,0,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82776 : Forces 14 118 13 [1,2,12,10,0,7,8,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step82777 : Forces 14 118 13 [1,2,0,10,12,7,8,0,6,0,11,5,4] [] Required := by
  refine priced 28 [(1,p 0xd9aa4972907128309414420834618830c2),(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x6cc524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step82778 : Forces 14 118 13 [1,2,0,10,0,7,8,12,6,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82779 : Forces 14 118 13 [1,2,0,10,0,7,8,0,6,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43763 : Forces 14 118 12 [1,2,0,10,0,7,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82776⟩, True.intro⟩, step82777⟩, True.intro⟩, True.intro⟩, step82778⟩, True.intro⟩, step82779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23208 : Forces 14 118 11 [1,2,0,10,0,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43759⟩, True.intro⟩, step43760⟩, True.intro⟩, True.intro⟩, step43761⟩, True.intro⟩, step43762⟩, step43763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43764 : Forces 14 118 12 [1,2,0,0,10,7,8,0,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step43765 : Forces 14 118 12 [1,2,11,0,10,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x36d9aa497290712830941478c41862082902),(1,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step43766 : Forces 14 118 12 [1,2,0,11,10,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0x1b6cd524a948389418420a2c518828c2),(555,p 0x1b6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step43767 : Forces 14 118 12 [1,2,0,0,10,7,8,11,6,0,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step43768 : Forces 14 118 12 [1,2,0,0,10,7,8,0,6,11,0,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step82780 : Forces 14 118 13 [1,2,0,0,10,7,8,0,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step82781 : Forces 14 118 13 [1,2,12,0,10,7,8,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step82782 : Forces 14 118 13 [1,2,0,12,10,7,8,0,6,0,11,5,4] [] Required := by
  refine priced 28 [(1,p 0xd9aa4972907128309414420834618830c2),(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x6cc524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step82783 : Forces 14 118 13 [1,2,0,0,10,7,8,12,6,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82784 : Forces 14 118 13 [1,2,0,0,10,7,8,0,6,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step43769 : Forces 14 118 12 [1,2,0,0,10,7,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82781⟩, step82782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82783⟩, True.intro⟩, step82784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23209 : Forces 14 118 11 [1,2,0,0,10,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43765⟩, step43766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43767⟩, True.intro⟩, step43768⟩, step43769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23210 : Forces 14 118 11 [1,2,0,0,0,7,8,10,6,0,0,5,4] [] Required := by
  refine priced 10002 [(143,p 0x6db35491aa40b51c528c4d33c618830c2),(143,p 0x6db354916a40a51c528c4cf2c518828c2),(785,p 0x1b6ca52452903cd24418820c2),(72,p 0x1b5ca52452903cd24418820c2),(571,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step23211 : Forces 14 118 11 [1,2,0,0,0,7,8,0,6,10,0,5,4] [] Required := by
  refine priced 10002 [(533,p 0x6cd5a86ad254a41c520c44f2c518828c2),(267,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(267,p 0x6cd5a862d254941c4a0c3cd24418820c2),(266,p 0xc5ac42103491c318818c2),(134,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step23212 : Forces 14 118 11 [1,2,0,0,0,7,8,0,6,0,10,5,4] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step12465 : Forces 14 118 10 [1,2,0,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step23206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23207⟩, step23208⟩, step23209⟩, True.intro⟩, True.intro⟩, step23210⟩, True.intro⟩, step23211⟩, step23212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5769 : Forces 14 118 9 [1,2,0,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12465
  decide +kernel

theorem step23213 : Forces 14 118 11 [1,2,0,0,0,7,0,8,6,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23214 : Forces 14 118 11 [1,2,10,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine priced 10002 [(497,p 0x6db354918a41528e62678c41862083102),(186,p 0x6d9294914a41324e61e58841842082102),(62,p 0x6d9294914a41120e61a58841842082102),(187,p 0x6d7294914a41120e61a58841842082102),(186,p 0x32a94a4911ce61a2108),(994,p 0x3252941ce7162108),(186,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step43770 : Forces 14 118 12 [1,2,0,10,0,7,0,8,6,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43771 : Forces 14 118 12 [1,2,11,10,0,7,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step43772 : Forces 14 118 12 [1,2,0,10,11,7,0,8,6,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step43773 : Forces 14 118 12 [1,2,0,10,0,7,11,8,6,0,0,5,4] [] Required := by
  refine priced 10002 [(357,p 0x36d9aa48c520528e294626414834618830c2),(833,p 0xdb25a9229481e314824418820c2),(120,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step43774 : Forces 14 118 12 [1,2,0,10,0,7,0,8,6,11,0,5,4] [] Required := by
  refine priced 10002 [(62,p 0x366ad435691ab41728e626414834618828c2),(63,p 0x366ad435691ab41528e622394834518828c2),(625,p 0x366ad4356916b41524e622394834518828c2),(63,p 0x366ad4356916b41524e62239482c518828c2),(312,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step82785 : Forces 14 118 13 [1,2,0,10,0,7,0,8,6,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82786 : Forces 14 118 13 [1,2,12,10,0,7,0,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step82787 : Forces 14 118 13 [1,2,0,10,12,7,0,8,6,0,11,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48d520a92730939441c834618830c2),(333,p 0x1929492641cc24418820c2),(333,p 0x39ce)] ?_
  decide +kernel

theorem step82788 : Forces 14 118 13 [1,2,0,10,0,7,12,8,6,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82789 : Forces 14 118 13 [1,2,0,10,0,7,0,8,6,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43775 : Forces 14 118 12 [1,2,0,10,0,7,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step82785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82786⟩, True.intro⟩, step82787⟩, True.intro⟩, step82788⟩, True.intro⟩, True.intro⟩, step82789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23215 : Forces 14 118 11 [1,2,0,10,0,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step43770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43771⟩, True.intro⟩, step43772⟩, True.intro⟩, step43773⟩, True.intro⟩, True.intro⟩, step43774⟩, step43775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23216 : Forces 14 118 11 [1,2,0,0,10,7,0,8,6,0,0,5,4] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step23217 : Forces 14 118 11 [1,2,0,0,0,7,10,8,6,0,0,5,4] [] Required := by
  refine priced 10002 [(143,p 0x6db35491aa40b51c528c4d33c618830c2),(143,p 0x6db354916a40a51c528c4cf2c518828c2),(785,p 0x1b6ca52452903cd24418820c2),(72,p 0x1b5ca52452903cd24418820c2),(571,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step23218 : Forces 14 118 11 [1,2,0,0,0,7,0,8,6,10,0,5,4] [] Required := by
  refine priced 9998 [(86,p 0x6cd5a86ad235682a51cc4cf34618830c2),(259,p 0x6cd5a86ad22d682a51cc44f34618828c2),(86,p 0x366ad435692a49cc44d2c518828c2),(345,p 0x366ad435692a49cc44d2c518820c2),(86,p 0x366ad435692a49cc3cd2c518820c2),(172,p 0x366ad435692a41cc3cd2c518820c2),(173,p 0x2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step43776 : Forces 14 118 12 [1,2,0,0,0,7,0,8,6,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43777 : Forces 14 118 12 [1,2,11,0,0,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82790 : Forces 14 118 13 [1,2,0,11,0,7,0,8,6,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82791 : Forces 14 118 13 [1,2,12,11,0,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82792 : Forces 14 118 13 [1,2,0,11,12,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step82793 : Forces 14 118 13 [1,2,0,11,0,7,12,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82794 : Forces 14 118 13 [1,2,0,11,0,7,0,8,6,12,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43778 : Forces 14 118 12 [1,2,0,11,0,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step82790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82791⟩, True.intro⟩, step82792⟩, True.intro⟩, step82793⟩, True.intro⟩, True.intro⟩, step82794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43779 : Forces 14 118 12 [1,2,0,0,11,7,0,8,6,0,10,5,4] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41524e612729134618830c2),(333,p 0x5ca52488e73091c318818c2),(333,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step43780 : Forces 14 118 12 [1,2,0,0,0,7,11,8,6,0,10,5,4] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step43781 : Forces 14 118 12 [1,2,0,0,0,7,0,8,6,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23219 : Forces 14 118 11 [1,2,0,0,0,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step43776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43777⟩, step43778⟩, step43779⟩, True.intro⟩, step43780⟩, True.intro⟩, True.intro⟩, step43781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12466 : Forces 14 118 10 [1,2,0,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step23213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23214⟩, step23215⟩, step23216⟩, True.intro⟩, step23217⟩, True.intro⟩, True.intro⟩, step23218⟩, step23219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5770 : Forces 14 118 9 [1,2,0,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12466
  decide +kernel

theorem step5771 : Forces 14 118 9 [1,2,0,0,0,7,0,0,6,8,0,5,4] [] Required := by
  refine priced 10001 [(379,p 0xd9ab50d5a4caa51cc4cf34618830c2),(227,p 0xd9ab50d5a4baa49cc44f34518828c2),(227,p 0xd9ab50d5a4aa649cc3cd24418820c2),(152,p 0x6cd5a8aa641cc3cd24418820c2),(303,p 0xc5ac89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step23220 : Forces 14 118 11 [1,2,0,0,0,7,0,0,6,0,8,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23221 : Forces 14 118 11 [1,2,10,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step43782 : Forces 14 118 12 [1,2,0,10,0,7,0,0,6,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43783 : Forces 14 118 12 [1,2,11,10,0,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step43784 : Forces 14 118 12 [1,2,0,10,11,7,0,0,6,0,8,5,4] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step82795 : Forces 14 118 13 [1,2,0,10,0,7,11,0,6,0,8,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82796 : Forces 14 118 13 [1,2,12,10,0,7,11,0,6,0,8,5,4] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step82797 : Forces 14 118 13 [1,2,0,10,12,7,11,0,6,0,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step82798 : Forces 14 118 13 [1,2,0,10,0,7,11,12,6,0,8,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82799 : Forces 14 118 13 [1,2,0,10,0,7,11,0,6,12,8,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step43785 : Forces 14 118 12 [1,2,0,10,0,7,11,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step82795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82796⟩, True.intro⟩, step82797⟩, True.intro⟩, True.intro⟩, step82798⟩, True.intro⟩, step82799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43786 : Forces 14 118 12 [1,2,0,10,0,7,0,11,6,0,8,5,4] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step43787 : Forces 14 118 12 [1,2,0,10,0,7,0,0,6,11,8,5,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step23222 : Forces 14 118 11 [1,2,0,10,0,7,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step43782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43783⟩, True.intro⟩, step43784⟩, True.intro⟩, step43785⟩, step43786⟩, True.intro⟩, step43787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23223 : Forces 14 118 11 [1,2,0,0,10,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step23224 : Forces 14 118 11 [1,2,0,0,0,7,10,0,6,0,8,5,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step43788 : Forces 14 118 12 [1,2,0,0,0,7,0,10,6,0,8,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43789 : Forces 14 118 12 [1,2,11,0,0,7,0,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step82800 : Forces 14 118 13 [1,2,0,11,0,7,0,10,6,0,8,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82801 : Forces 14 118 13 [1,2,12,11,0,7,0,10,6,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step82802 : Forces 14 118 13 [1,2,0,11,12,7,0,10,6,0,8,5,4] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159681 : Forces 14 118 15 [1,2,0,11,0,7,12,10,6,0,8,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159682 : Forces 14 118 15 [1,2,14,11,0,7,12,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step173284 : Forces 14 118 16 [1,2,0,11,14,7,12,10,6,0,8,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173285 : Forces 14 118 16 [1,2,15,11,14,7,12,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step173286 : Forces 14 118 16 [1,2,0,11,14,7,12,10,6,15,8,5,4] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step159683 : Forces 14 118 15 [1,2,0,11,14,7,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step173284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159684 : Forces 14 118 15 [1,2,0,11,0,7,12,10,6,14,8,5,4] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step130878 : Forces 14 118 14 [1,2,0,11,0,7,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step159681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159682⟩, True.intro⟩, step159683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82803 : Forces 14 118 13 [1,2,0,11,0,7,12,10,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step130878
  decide +kernel

theorem step82804 : Forces 14 118 13 [1,2,0,11,0,7,0,10,6,12,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43790 : Forces 14 118 12 [1,2,0,11,0,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step82800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82801⟩, True.intro⟩, step82802⟩, True.intro⟩, step82803⟩, True.intro⟩, True.intro⟩, step82804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43791 : Forces 14 118 12 [1,2,0,0,11,7,0,10,6,0,8,5,4] [] Required := by
  refine priced 10003 [(175,p 0x1b35491aa41728e612729134618830c2),(176,p 0x1b35491aa41524e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step43792 : Forces 14 118 12 [1,2,0,0,0,7,11,10,6,0,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43793 : Forces 14 118 12 [1,2,0,0,0,7,0,10,6,11,8,5,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step23225 : Forces 14 118 11 [1,2,0,0,0,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step43788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43789⟩, step43790⟩, step43791⟩, True.intro⟩, step43792⟩, True.intro⟩, True.intro⟩, step43793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23226 : Forces 14 118 11 [1,2,0,0,0,7,0,0,6,10,8,5,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12467 : Forces 14 118 10 [1,2,0,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step23220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23221⟩, step23222⟩, step23223⟩, True.intro⟩, step23224⟩, step23225⟩, True.intro⟩, step23226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5772 : Forces 14 118 9 [1,2,0,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine advance 11 13 ?_ step12467
  decide +kernel

theorem step2435 : Forces 14 118 8 [1,2,0,0,0,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step5765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5766⟩, step5767⟩, step5768⟩, True.intro⟩, step5769⟩, step5770⟩, True.intro⟩, step5771⟩, step5772⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
