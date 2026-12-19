import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11680 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40647 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step78092 : Forces 14 118 12 [1,8,10,7,0,6,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step78093 : Forces 14 118 12 [1,8,10,7,11,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step78094 : Forces 14 118 12 [1,8,10,7,0,6,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step126101 : Forces 14 118 13 [1,8,10,7,0,6,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126102 : Forces 14 118 13 [1,8,10,7,12,6,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126103 : Forces 14 118 13 [1,8,10,7,0,6,12,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126104 : Forces 14 118 13 [1,8,10,7,0,6,0,11,4,12,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0xd98b51320e61a2948)] ?_
  decide +kernel

theorem step126105 : Forces 14 118 13 [1,8,10,7,0,6,0,11,4,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step78095 : Forces 14 118 12 [1,8,10,7,0,6,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126102⟩, True.intro⟩, step126103⟩, True.intro⟩, True.intro⟩, step126104⟩, step126105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78096 : Forces 14 118 12 [1,8,10,7,0,6,0,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x366ad435692aa92730f18a40c51852882942),(185,p 0xd9ab50d5a4aaa49cc3c62902946),(556,p 0x4c739c294a)] ?_
  decide +kernel

theorem step78097 : Forces 14 118 12 [1,8,10,7,0,6,0,0,4,0,11,3,2] [] Required := by
  refine priced 10004 [(313,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(1562,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step40648 : Forces 14 118 11 [1,8,10,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78093⟩, True.intro⟩, step78094⟩, step78095⟩, True.intro⟩, step78096⟩, step78097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40649 : Forces 14 118 11 [1,8,0,7,10,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step78098 : Forces 14 118 12 [1,8,0,7,0,6,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126106 : Forces 14 118 13 [1,8,11,7,0,6,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126107 : Forces 14 118 13 [1,8,11,7,12,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step126108 : Forces 14 118 13 [1,8,11,7,0,6,10,12,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step126109 : Forces 14 118 13 [1,8,11,7,0,6,10,0,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step126110 : Forces 14 118 13 [1,8,11,7,0,6,10,0,4,0,12,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9aa495250712830f1ca40c51852882942),(851,p 0x36629254941c4a0c3c72902946),(638,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step78099 : Forces 14 118 12 [1,8,11,7,0,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126107⟩, True.intro⟩, True.intro⟩, step126108⟩, True.intro⟩, step126109⟩, step126110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78100 : Forces 14 118 12 [1,8,0,7,11,6,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step126111 : Forces 14 118 13 [1,8,0,7,0,6,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126112 : Forces 14 118 13 [1,8,12,7,0,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step126113 : Forces 14 118 13 [1,8,0,7,12,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step126114 : Forces 14 118 13 [1,8,0,7,0,6,10,11,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step126115 : Forces 14 118 13 [1,8,0,7,0,6,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step78101 : Forces 14 118 12 [1,8,0,7,0,6,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126112⟩, True.intro⟩, step126113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126114⟩, step126115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78102 : Forces 14 118 12 [1,8,0,7,0,6,10,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78103 : Forces 14 118 12 [1,8,0,7,0,6,10,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40650 : Forces 14 118 11 [1,8,0,7,0,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78099⟩, True.intro⟩, step78100⟩, True.intro⟩, True.intro⟩, step78101⟩, True.intro⟩, step78102⟩, step78103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78104 : Forces 14 118 12 [1,8,0,7,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step126116 : Forces 14 118 13 [1,8,11,7,0,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step126117 : Forces 14 118 13 [1,8,11,7,12,6,0,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step126118 : Forces 14 118 13 [1,8,11,7,0,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step126119 : Forces 14 118 13 [1,8,11,7,0,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step157373 : Forces 14 118 14 [1,8,11,7,0,6,0,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step157374 : Forces 14 118 14 [1,8,11,7,13,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157375 : Forces 14 118 14 [1,8,11,7,0,6,13,10,4,0,12,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step157376 : Forces 14 118 14 [1,8,11,7,0,6,0,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step126120 : Forces 14 118 13 [1,8,11,7,0,6,0,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157374⟩, True.intro⟩, step157375⟩, True.intro⟩, True.intro⟩, step157376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78105 : Forces 14 118 12 [1,8,11,7,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126117⟩, True.intro⟩, step126118⟩, True.intro⟩, True.intro⟩, step126119⟩, step126120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78106 : Forces 14 118 12 [1,8,0,7,11,6,0,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126121 : Forces 14 118 13 [1,8,0,7,0,6,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126122 : Forces 14 118 13 [1,8,12,7,0,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step126123 : Forces 14 118 13 [1,8,0,7,12,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step126124 : Forces 14 118 13 [1,8,0,7,0,6,11,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step126125 : Forces 14 118 13 [1,8,0,7,0,6,11,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78107 : Forces 14 118 12 [1,8,0,7,0,6,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126122⟩, True.intro⟩, step126123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126124⟩, step126125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78108 : Forces 14 118 12 [1,8,0,7,0,6,0,10,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step78109 : Forces 14 118 12 [1,8,0,7,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40651 : Forces 14 118 11 [1,8,0,7,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78105⟩, True.intro⟩, step78106⟩, True.intro⟩, step78107⟩, True.intro⟩, True.intro⟩, step78108⟩, step78109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40652 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step78110 : Forces 14 118 12 [1,8,0,7,0,6,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step78111 : Forces 14 118 12 [1,8,11,7,0,6,0,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(313,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(1562,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step78112 : Forces 14 118 12 [1,8,0,7,11,6,0,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(312,p 0x1b354932a92730939441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492a992730839439c834518828c2),(312,p 0x2239ce)] ?_
  decide +kernel

theorem step126126 : Forces 14 118 13 [1,8,0,7,0,6,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126127 : Forces 14 118 13 [1,8,12,7,0,6,11,0,4,0,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9aa495250712830f1ca40c51852882942),(555,p 0x366a9254941c4a0c3c72903146),(2222,p 0x4210)] ?_
  decide +kernel

theorem step126128 : Forces 14 118 13 [1,8,0,7,12,6,11,0,4,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834518828c2),(1,p 0x6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step126129 : Forces 14 118 13 [1,8,0,7,0,6,11,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e39482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step126130 : Forces 14 118 13 [1,8,0,7,0,6,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78113 : Forces 14 118 12 [1,8,0,7,0,6,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126127⟩, True.intro⟩, step126128⟩, True.intro⟩, True.intro⟩, step126129⟩, True.intro⟩, step126130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78114 : Forces 14 118 12 [1,8,0,7,0,6,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78115 : Forces 14 118 12 [1,8,0,7,0,6,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40653 : Forces 14 118 11 [1,8,0,7,0,6,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78111⟩, True.intro⟩, step78112⟩, True.intro⟩, step78113⟩, step78114⟩, True.intro⟩, step78115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21741 : Forces 14 118 10 [1,8,0,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40648⟩, True.intro⟩, step40649⟩, True.intro⟩, step40650⟩, step40651⟩, True.intro⟩, step40652⟩, step40653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11681 : Forces 14 118 9 [1,8,0,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21741
  decide +kernel

theorem step11682 : Forces 14 118 9 [1,0,8,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 100 [(2,p 0xdb66a926d528e62641481ca31a3082),(8,p 0xdb6629255324e61e314818a3122082),(1,p 0x6d5294926990730d14a4122082),(3,p 0x6d529492688e730d14a4122082)] ?_
  decide +kernel

theorem step11683 : Forces 14 118 9 [1,0,0,7,8,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step11684 : Forces 14 118 9 [1,0,0,7,0,6,8,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11685 : Forces 14 118 9 [1,0,0,7,0,6,0,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(517,p 0xdb66a9235482a51cc4c829069a3082),(173,p 0xdb66a9229482649cc3c62905922082),(301,p 0xdae529229482649cc3462904922082),(259,p 0x18b58739c38a1082),(517,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step11686 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,8,0,3,2] [] Required := by
  refine priced 49 [(4,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0xd9ab50d5a4aaa49cc3462905922082),(1,p 0x44f1ce60a1082)] ?_
  decide +kernel

theorem step11687 : Forces 14 118 9 [1,0,0,7,0,6,0,0,4,0,8,3,2] [] Required := by
  refine priced 10006 [(132,p 0x6cd524daa49cc4c829079a3082),(263,p 0x6cd524aa649cc3c72906962882),(658,p 0x6cd524aa649cc3c72906922082),(394,p 0x4c739c38a1082),(527,p 0x111ce70a1082),(394,p 0x21080a1082)] ?_
  decide +kernel

theorem step4923 : Forces 14 118 8 [1,0,0,7,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11681⟩, step11682⟩, True.intro⟩, step11683⟩, True.intro⟩, step11684⟩, step11685⟩, True.intro⟩, step11686⟩, step11687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4924 : Forces 14 118 8 [1,0,0,0,7,6,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step11688 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40654 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step78116 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126131 : Forces 14 118 13 [1,8,10,11,0,6,7,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126132 : Forces 14 118 13 [1,8,10,11,12,6,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126133 : Forces 14 118 13 [1,8,10,11,0,6,7,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step126134 : Forces 14 118 13 [1,8,10,11,0,6,7,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step172211 : Forces 14 118 15 [1,8,10,11,0,6,7,0,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172212 : Forces 14 118 15 [1,8,10,11,14,6,7,0,4,0,12,3,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd524a928389418420a),(769,p 0x15294926420e),(770,p 0x54a5244a10)] ?_
  decide +kernel

theorem step172213 : Forces 14 118 15 [1,8,10,11,0,6,7,14,4,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172214 : Forces 14 118 15 [1,8,10,11,0,6,7,0,4,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step157377 : Forces 14 118 14 [1,8,10,11,0,6,7,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172212⟩, True.intro⟩, True.intro⟩, step172213⟩, True.intro⟩, step172214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126135 : Forces 14 118 13 [1,8,10,11,0,6,7,0,4,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step157377
  decide +kernel

theorem step78117 : Forces 14 118 12 [1,8,10,11,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126132⟩, True.intro⟩, True.intro⟩, step126133⟩, True.intro⟩, step126134⟩, step126135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78118 : Forces 14 118 12 [1,8,10,0,11,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(417,p 0xdaa52924c841c2108),(417,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step78119 : Forces 14 118 12 [1,8,10,0,0,6,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step78120 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,11,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x366ad4356936520e29062678e41862083102),(1,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step126136 : Forces 14 118 13 [1,8,10,0,0,6,7,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step126137 : Forces 14 118 13 [1,8,10,12,0,6,7,0,4,0,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72903146),(1539,p 0x2a52924c841c314a),(769,p 0x294a)] ?_
  decide +kernel

theorem step126138 : Forces 14 118 13 [1,8,10,0,12,6,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step126139 : Forces 14 118 13 [1,8,10,0,0,6,7,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126140 : Forces 14 118 13 [1,8,10,0,0,6,7,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78121 : Forces 14 118 12 [1,8,10,0,0,6,7,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126137⟩, step126138⟩, True.intro⟩, True.intro⟩, step126139⟩, True.intro⟩, step126140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40655 : Forces 14 118 11 [1,8,10,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78117⟩, step78118⟩, True.intro⟩, True.intro⟩, step78119⟩, True.intro⟩, step78120⟩, step78121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78122 : Forces 14 118 12 [1,8,0,10,0,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126141 : Forces 14 118 13 [1,8,11,10,0,6,7,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126142 : Forces 14 118 13 [1,8,11,10,12,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step126143 : Forces 14 118 13 [1,8,11,10,0,6,7,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step126144 : Forces 14 118 13 [1,8,11,10,0,6,7,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step172215 : Forces 14 118 15 [1,8,11,10,0,6,7,0,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172216 : Forces 14 118 15 [1,8,11,10,14,6,7,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step172217 : Forces 14 118 15 [1,8,11,10,0,6,7,14,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step172218 : Forces 14 118 15 [1,8,11,10,0,6,7,0,4,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step157378 : Forces 14 118 14 [1,8,11,10,0,6,7,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172216⟩, True.intro⟩, True.intro⟩, step172217⟩, True.intro⟩, step172218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126145 : Forces 14 118 13 [1,8,11,10,0,6,7,0,4,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step157378
  decide +kernel

theorem step78123 : Forces 14 118 12 [1,8,11,10,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126142⟩, True.intro⟩, True.intro⟩, step126143⟩, True.intro⟩, step126144⟩, step126145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78124 : Forces 14 118 12 [1,8,0,10,11,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78125 : Forces 14 118 12 [1,8,0,10,0,6,7,11,4,0,0,3,2] [] Required := by
  refine priced 9998 [(86,p 0x36d9aa48d5205a8e29462649483c618830c2),(345,p 0x36d9aa48d5205a8e294626394834518828c2),(86,p 0x36d9aa48d520528e294626394834518828c2),(86,p 0xdaa529229481a294824418818c2),(1035,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step78126 : Forces 14 118 12 [1,8,0,10,0,6,7,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78127 : Forces 14 118 12 [1,8,0,10,0,6,7,0,4,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step40656 : Forces 14 118 11 [1,8,0,10,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78123⟩, True.intro⟩, step78124⟩, True.intro⟩, True.intro⟩, step78125⟩, True.intro⟩, step78126⟩, step78127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40657 : Forces 14 118 11 [1,8,0,0,10,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(758,p 0x6db35492a520e250612828f34518828c2),(151,p 0x6db35492a520e250612828f2c418820c2),(455,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step40658 : Forces 14 118 11 [1,8,0,0,0,6,7,10,4,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x6db35491aa40a51c528c4cf34518828c2),(285,p 0x6db354918a40a51c528c4cf2c518828c2),(1143,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40659 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40660 : Forces 14 118 11 [1,8,0,0,0,6,7,0,4,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21742 : Forces 14 118 10 [1,8,0,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40655⟩, step40656⟩, step40657⟩, True.intro⟩, True.intro⟩, step40658⟩, True.intro⟩, step40659⟩, step40660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11689 : Forces 14 118 9 [1,8,0,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21742
  decide +kernel

theorem step21743 : Forces 14 118 10 [1,0,8,0,0,6,7,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78128 : Forces 14 118 12 [1,9,8,0,0,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126146 : Forces 14 118 13 [1,9,8,11,0,6,7,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126147 : Forces 14 118 13 [1,9,8,11,12,6,7,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step126148 : Forces 14 118 13 [1,9,8,11,0,6,7,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step126149 : Forces 14 118 13 [1,9,8,11,0,6,7,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126150 : Forces 14 118 13 [1,9,8,11,0,6,7,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78129 : Forces 14 118 12 [1,9,8,11,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126147⟩, True.intro⟩, True.intro⟩, step126148⟩, True.intro⟩, step126149⟩, step126150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78130 : Forces 14 118 12 [1,9,8,0,11,6,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step78131 : Forces 14 118 12 [1,9,8,0,0,6,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step78132 : Forces 14 118 12 [1,9,8,0,0,6,7,0,4,11,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x366ad4356936520e29062678e41862083102),(1,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step78133 : Forces 14 118 12 [1,9,8,0,0,6,7,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(667,p 0x1b35492a4a0e25061e68a41842082102),(1333,p 0x2a52924c841c6922106),(1333,p 0x14a5084206922106)] ?_
  decide +kernel

theorem step40661 : Forces 14 118 11 [1,9,8,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78129⟩, step78130⟩, True.intro⟩, True.intro⟩, step78131⟩, True.intro⟩, step78132⟩, step78133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21744 : Forces 14 118 10 [1,9,8,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40661
  decide +kernel

theorem step21745 : Forces 14 118 10 [1,0,8,9,0,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step21746 : Forces 14 118 10 [1,0,8,0,9,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21747 : Forces 14 118 10 [1,0,8,0,0,6,7,9,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step21748 : Forces 14 118 10 [1,0,8,0,0,6,7,0,4,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step21749 : Forces 14 118 10 [1,0,8,0,0,6,7,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11690 : Forces 14 118 9 [1,0,8,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21744⟩, True.intro⟩, step21745⟩, step21746⟩, True.intro⟩, True.intro⟩, step21747⟩, True.intro⟩, step21748⟩, step21749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11691 : Forces 14 118 9 [1,0,0,8,0,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11692 : Forces 14 118 9 [1,0,0,0,8,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11693 : Forces 14 118 9 [1,0,0,0,0,6,7,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(76,p 0x6db354918a40a51c99e69a3082),(382,p 0x6db354916a40a51c99e6962882),(76,p 0x36d9aa48a52079e6962882),(229,p 0x36d9aa48a52079a5922082),(153,p 0x36d98a48a52079a5922082),(382,p 0x1b54a52469648e1882),(76,p 0x1b54a52469248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step11694 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11695 : Forces 14 118 9 [1,0,0,0,0,6,7,0,4,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4925 : Forces 14 118 8 [1,0,0,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11689⟩, step11690⟩, step11691⟩, step11692⟩, True.intro⟩, True.intro⟩, step11693⟩, True.intro⟩, step11694⟩, step11695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11696 : Forces 14 118 9 [1,0,0,0,0,6,0,7,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9054939889e6962882),(2,p 0x1b6ca52452904c839879a4922082),(2,p 0x36529444739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40662 : Forces 14 118 11 [1,8,0,0,0,6,0,7,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step40663 : Forces 14 118 11 [1,8,10,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e62678c41862083102),(1111,p 0xdaa52924473986922106),(555,p 0x2108)] ?_
  decide +kernel

theorem step126151 : Forces 14 118 13 [1,8,0,10,0,6,0,7,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157379 : Forces 14 118 14 [1,8,12,10,0,6,0,7,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step157380 : Forces 14 118 14 [1,8,12,10,13,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939441c8),(227,p 0x6d529492641cc)] ?_
  decide +kernel

theorem step157381 : Forces 14 118 14 [1,8,12,10,0,6,13,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step157382 : Forces 14 118 14 [1,8,12,10,0,6,0,7,4,13,0,3,2] [] Required := by
  refine priced 5001 [(184,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(147,p 0x1b356a1ab48d5a0a92731118a40c51852882942),(257,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step172219 : Forces 14 118 15 [1,8,12,10,0,6,0,7,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step172220 : Forces 14 118 15 [1,8,12,10,14,6,0,7,4,0,13,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step172221 : Forces 14 118 15 [1,8,12,10,0,6,14,7,4,0,13,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step172222 : Forces 14 118 15 [1,8,12,10,0,6,0,7,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157383 : Forces 14 118 14 [1,8,12,10,0,6,0,7,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172220⟩, True.intro⟩, step172221⟩, True.intro⟩, True.intro⟩, step172222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126152 : Forces 14 118 13 [1,8,12,10,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157380⟩, True.intro⟩, step157381⟩, True.intro⟩, True.intro⟩, step157382⟩, step157383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126153 : Forces 14 118 13 [1,8,0,10,12,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126154 : Forces 14 118 13 [1,8,0,10,0,6,12,7,4,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa48d520528e294626414834518828c2),(370,p 0xdaa529229481a294824418820c2),(555,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step126155 : Forces 14 118 13 [1,8,0,10,0,6,0,7,4,12,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad435691ab41528e626414834518828c2),(166,p 0x366ad435691ab41524e61e31482c418820c2)] ?_
  decide +kernel

theorem step126156 : Forces 14 118 13 [1,8,0,10,0,6,0,7,4,0,12,3,2] [] Required := by
  refine priced 9997 [(476,p 0x1b35491aa41528e626414834618830c2),(238,p 0x1b35491aa41528e626394834518828c2),(953,p 0x739c18c6)] ?_
  decide +kernel

theorem step78134 : Forces 14 118 12 [1,8,0,10,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126152⟩, True.intro⟩, step126153⟩, True.intro⟩, step126154⟩, True.intro⟩, True.intro⟩, step126155⟩, step126156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40664 : Forces 14 118 11 [1,8,0,10,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step78134
  decide +kernel

theorem step40665 : Forces 14 118 11 [1,8,0,0,10,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40666 : Forces 14 118 11 [1,8,0,0,0,6,10,7,4,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x6db35491aa40a51c528c4cf34518828c2),(285,p 0x6db354918a40a51c528c4cf2c518828c2),(1143,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40667 : Forces 14 118 11 [1,8,0,0,0,6,0,7,4,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40668 : Forces 14 118 11 [1,8,0,0,0,6,0,7,4,0,10,3,2] [] Required := by
  refine priced 10000 [(635,p 0x366a9235482a51cc4cf34518828c2),(79,p 0x366a922d482649cc3cd2c418820c2),(318,p 0x294a2239cc3491c318818c2),(873,p 0x739c59218c6),(397,p 0x59218c6),(873,p 0x1218c6)] ?_
  decide +kernel

theorem step21750 : Forces 14 118 10 [1,8,0,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40663⟩, step40664⟩, step40665⟩, True.intro⟩, step40666⟩, True.intro⟩, True.intro⟩, step40667⟩, step40668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11697 : Forces 14 118 9 [1,8,0,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21750
  decide +kernel

theorem step11698 : Forces 14 118 9 [1,0,8,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step11699 : Forces 14 118 9 [1,0,0,8,0,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(517,p 0xdb66a9235482a51cc4c829069a3082),(173,p 0xdb66a9229482649cc3c62905922082),(301,p 0xdae529229482649cc3462904922082),(259,p 0x18b58739c38a1082),(517,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step11700 : Forces 14 118 9 [1,0,0,0,8,6,0,7,4,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11701 : Forces 14 118 9 [1,0,0,0,0,6,8,7,4,0,0,3,2] [] Required := by
  refine priced 9999 [(76,p 0x6db354918a40a51c99e69a3082),(382,p 0x6db354916a40a51c99e6962882),(76,p 0x36d9aa48a52079e6962882),(229,p 0x36d9aa48a52079a5922082),(153,p 0x36d98a48a52079a5922082),(382,p 0x1b54a52469648e1882),(76,p 0x1b54a52469248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step11702 : Forces 14 118 9 [1,0,0,0,0,6,0,7,4,8,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11703 : Forces 14 118 9 [1,0,0,0,0,6,0,7,4,0,8,3,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4926 : Forces 14 118 8 [1,0,0,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11697⟩, step11698⟩, step11699⟩, step11700⟩, True.intro⟩, step11701⟩, True.intro⟩, True.intro⟩, step11702⟩, step11703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4927 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,7,0,3,2] [] Required := by
  refine priced 10006 [(354,p 0x1b356a1ab49b54a39899e69a3082),(303,p 0x1b356a1ab49754939889e6962882),(101,p 0x1b356a1ab49554939879a5922082),(101,p 0x1b356a1ab4954c839879a5922082),(101,p 0x1b356a1ab4954c839879a4922082),(707,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4928 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,0,7,3,2] [] Required := by
  refine priced 10003 [(533,p 0xd9aa4954c939879e6922082),(534,p 0xd9aa4954c939879a5922082),(266,p 0x14a5133c739869238e1882),(134,p 0x14a5133c739869238a1082),(533,p 0x133c739869238a1082),(133,p 0x4c739c69238a1082),(400,p 0x842059238a1082)] ?_
  decide +kernel

end Pure14L118
