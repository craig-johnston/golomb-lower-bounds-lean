import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39128 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74574 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74575 : Forces 14 118 12 [1,6,10,11,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x6db35492a520e4c83143988),(377,p 0x6db31492a520e4c83143988),(189,p 0x6db31492a520e4c73143988),(94,p 0x36d94a493250722398a),(283,p 0x36c94a493250722398a),(283,p 0x36c94a49325071e398a),(94,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step122083 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122084 : Forces 14 118 13 [1,6,10,12,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step122085 : Forces 14 118 13 [1,6,10,0,8,11,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155081 : Forces 14 118 14 [1,6,10,0,8,11,4,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155082 : Forces 14 118 14 [1,6,10,13,8,11,4,0,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155083 : Forces 14 118 14 [1,6,10,0,8,11,4,13,9,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155084 : Forces 14 118 14 [1,6,10,0,8,11,4,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122086 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155083⟩, True.intro⟩, True.intro⟩, step155084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122087 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74576 : Forces 14 118 12 [1,6,10,0,8,11,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122085⟩, True.intro⟩, step122086⟩, step122087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122088 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122089 : Forces 14 118 13 [1,6,10,12,8,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122090 : Forces 14 118 13 [1,6,10,0,8,12,4,11,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step155085 : Forces 14 118 14 [1,6,10,0,8,0,4,11,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155086 : Forces 14 118 14 [1,6,10,13,8,0,4,11,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155087 : Forces 14 118 14 [1,6,10,0,8,13,4,11,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155088 : Forces 14 118 14 [1,6,10,0,8,0,4,11,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122091 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155086⟩, True.intro⟩, step155087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122092 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74577 : Forces 14 118 12 [1,6,10,0,8,0,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122089⟩, True.intro⟩, step122090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122091⟩, step122092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122093 : Forces 14 118 13 [1,6,10,0,8,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122094 : Forces 14 118 13 [1,6,10,12,8,0,4,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122095 : Forces 14 118 13 [1,6,10,0,8,12,4,0,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122096 : Forces 14 118 13 [1,6,10,0,8,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122097 : Forces 14 118 13 [1,6,10,0,8,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74578 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step122093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122094⟩, True.intro⟩, step122095⟩, True.intro⟩, step122096⟩, True.intro⟩, True.intro⟩, step122097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74579 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39129 : Forces 14 118 11 [1,6,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74575⟩, True.intro⟩, step74576⟩, True.intro⟩, step74577⟩, True.intro⟩, step74578⟩, step74579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74580 : Forces 14 118 12 [1,6,0,10,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74581 : Forces 14 118 12 [1,6,11,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step74582 : Forces 14 118 12 [1,6,0,10,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa4952907128309414420834518828c2),(256,p 0x1b6cd524a948389418420a34518828c2),(257,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step122098 : Forces 14 118 13 [1,6,0,10,8,0,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122099 : Forces 14 118 13 [1,6,12,10,8,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122100 : Forces 14 118 13 [1,6,0,10,8,12,4,11,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122101 : Forces 14 118 13 [1,6,0,10,8,0,4,11,9,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122102 : Forces 14 118 13 [1,6,0,10,8,0,4,11,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74583 : Forces 14 118 12 [1,6,0,10,8,0,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122099⟩, True.intro⟩, True.intro⟩, step122100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122101⟩, step122102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74584 : Forces 14 118 12 [1,6,0,10,8,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step122103 : Forces 14 118 13 [1,6,0,10,8,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122104 : Forces 14 118 13 [1,6,12,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122105 : Forces 14 118 13 [1,6,0,10,8,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122106 : Forces 14 118 13 [1,6,0,10,8,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122107 : Forces 14 118 13 [1,6,0,10,8,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74585 : Forces 14 118 12 [1,6,0,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step122103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122104⟩, True.intro⟩, True.intro⟩, step122105⟩, True.intro⟩, step122106⟩, True.intro⟩, step122107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39130 : Forces 14 118 11 [1,6,0,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74581⟩, True.intro⟩, True.intro⟩, step74582⟩, True.intro⟩, step74583⟩, True.intro⟩, step74584⟩, step74585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74586 : Forces 14 118 12 [1,6,0,0,8,10,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74587 : Forces 14 118 12 [1,6,11,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step74588 : Forces 14 118 12 [1,6,0,11,8,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa4952907128309414420834518828c2),(256,p 0x1b6cd524a948389418420a34518828c2),(257,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step74589 : Forces 14 118 12 [1,6,0,0,8,10,4,11,9,0,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d5206a8e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step122108 : Forces 14 118 13 [1,6,0,0,8,10,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122109 : Forces 14 118 13 [1,6,12,0,8,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step122110 : Forces 14 118 13 [1,6,0,12,8,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122111 : Forces 14 118 13 [1,6,0,0,8,10,4,12,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step122112 : Forces 14 118 13 [1,6,0,0,8,10,4,0,9,11,12,3,2] [] Required := by
  refine priced 40 [(3,p 0x2a520e250610828f2c418820c2),(1,p 0x13250710830f2c418820c2),(4,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step74590 : Forces 14 118 12 [1,6,0,0,8,10,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step122108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122109⟩, step122110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122111⟩, True.intro⟩, True.intro⟩, step122112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74591 : Forces 14 118 12 [1,6,0,0,8,10,4,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39131 : Forces 14 118 11 [1,6,0,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74587⟩, step74588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74589⟩, True.intro⟩, step74590⟩, step74591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74592 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step122113 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122114 : Forces 14 118 13 [1,6,11,12,8,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step122115 : Forces 14 118 13 [1,6,11,0,8,12,4,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step155089 : Forces 14 118 14 [1,6,11,0,8,0,4,10,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155090 : Forces 14 118 14 [1,6,11,13,8,0,4,10,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155091 : Forces 14 118 14 [1,6,11,0,8,13,4,10,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155092 : Forces 14 118 14 [1,6,11,0,8,0,4,10,9,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122116 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155090⟩, True.intro⟩, step155091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122117 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74593 : Forces 14 118 12 [1,6,11,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122114⟩, True.intro⟩, step122115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122116⟩, step122117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74594 : Forces 14 118 12 [1,6,0,11,8,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step74595 : Forces 14 118 12 [1,6,0,0,8,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step122118 : Forces 14 118 13 [1,6,0,0,8,0,4,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122119 : Forces 14 118 13 [1,6,12,0,8,0,4,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122120 : Forces 14 118 13 [1,6,0,12,8,0,4,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122121 : Forces 14 118 13 [1,6,0,0,8,12,4,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122122 : Forces 14 118 13 [1,6,0,0,8,0,4,10,9,11,12,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step74596 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step122118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122119⟩, step122120⟩, True.intro⟩, step122121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74597 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39132 : Forces 14 118 11 [1,6,0,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74593⟩, step74594⟩, True.intro⟩, step74595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74596⟩, step74597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74598 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122123 : Forces 14 118 13 [1,6,11,0,8,0,4,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122124 : Forces 14 118 13 [1,6,11,12,8,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step155093 : Forces 14 118 14 [1,6,11,0,8,12,4,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155094 : Forces 14 118 14 [1,6,11,13,8,12,4,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step155095 : Forces 14 118 14 [1,6,11,0,8,12,4,13,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155096 : Forces 14 118 14 [1,6,11,0,8,12,4,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122125 : Forces 14 118 13 [1,6,11,0,8,12,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step155093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155095⟩, True.intro⟩, True.intro⟩, step155096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155097 : Forces 14 118 14 [1,6,11,0,8,0,4,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155098 : Forces 14 118 14 [1,6,11,13,8,0,4,12,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step155099 : Forces 14 118 14 [1,6,11,0,8,13,4,12,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step155100 : Forces 14 118 14 [1,6,11,0,8,0,4,12,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122126 : Forces 14 118 13 [1,6,11,0,8,0,4,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step155097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155098⟩, True.intro⟩, step155099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122127 : Forces 14 118 13 [1,6,11,0,8,0,4,0,9,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74599 : Forces 14 118 12 [1,6,11,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step122123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122124⟩, True.intro⟩, step122125⟩, True.intro⟩, step122126⟩, True.intro⟩, True.intro⟩, step122127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74600 : Forces 14 118 12 [1,6,0,11,8,0,4,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step74601 : Forces 14 118 12 [1,6,0,0,8,11,4,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step122128 : Forces 14 118 13 [1,6,0,0,8,0,4,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122129 : Forces 14 118 13 [1,6,12,0,8,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122130 : Forces 14 118 13 [1,6,0,12,8,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122131 : Forces 14 118 13 [1,6,0,0,8,12,4,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122132 : Forces 14 118 13 [1,6,0,0,8,0,4,11,9,10,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74602 : Forces 14 118 12 [1,6,0,0,8,0,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step122128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122129⟩, step122130⟩, True.intro⟩, step122131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74603 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,10,11,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step39133 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step74598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74599⟩, step74600⟩, True.intro⟩, step74601⟩, True.intro⟩, step74602⟩, True.intro⟩, True.intro⟩, step74603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74604 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122133 : Forces 14 118 13 [1,6,11,0,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step122134 : Forces 14 118 13 [1,6,11,12,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49325071e398a),(1,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step122135 : Forces 14 118 13 [1,6,11,0,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step122136 : Forces 14 118 13 [1,6,11,0,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step122137 : Forces 14 118 13 [1,6,11,0,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step74605 : Forces 14 118 12 [1,6,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step122133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122134⟩, True.intro⟩, step122135⟩, True.intro⟩, step122136⟩, True.intro⟩, step122137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122138 : Forces 14 118 13 [1,6,0,11,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122139 : Forces 14 118 13 [1,6,12,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step170913 : Forces 14 118 15 [1,6,0,11,8,12,4,0,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step170914 : Forces 14 118 15 [1,6,14,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step170915 : Forces 14 118 15 [1,6,0,11,8,12,4,14,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step170916 : Forces 14 118 15 [1,6,0,11,8,12,4,0,9,14,10,3,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step155101 : Forces 14 118 14 [1,6,0,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170915⟩, True.intro⟩, step170916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122140 : Forces 14 118 13 [1,6,0,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155101
  decide +kernel

theorem step170917 : Forces 14 118 15 [1,6,0,11,8,0,4,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170918 : Forces 14 118 15 [1,6,14,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step186090 : Forces 14 118 18 [1,6,0,11,8,14,4,12,9,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186847 : Forces 14 118 21 [1,6,17,11,8,14,4,12,9,0,10,3,2] [20] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186848 : Forces 14 118 21 [1,6,17,11,8,14,4,12,9,20,10,3,2] [] Required := by
  refine collision 0 4 9 13 35 ?_
  decide +kernel

theorem step186818 : Forces 14 118 20 [1,6,17,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186686 : Forces 14 118 19 [1,6,17,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step186818
  decide +kernel

theorem step186091 : Forces 14 118 18 [1,6,17,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step186686
  decide +kernel

theorem step186092 : Forces 14 118 18 [1,6,0,11,8,14,4,12,9,17,10,3,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step184185 : Forces 14 118 17 [1,6,0,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179392 : Forces 14 118 16 [1,6,0,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step184185
  decide +kernel

theorem step170919 : Forces 14 118 15 [1,6,0,11,8,14,4,12,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179392
  decide +kernel

theorem step170920 : Forces 14 118 15 [1,6,0,11,8,0,4,12,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155102 : Forces 14 118 14 [1,6,0,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170918⟩, True.intro⟩, True.intro⟩, step170919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122141 : Forces 14 118 13 [1,6,0,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155102
  decide +kernel

theorem step122142 : Forces 14 118 13 [1,6,0,11,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74606 : Forces 14 118 12 [1,6,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step122138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122139⟩, True.intro⟩, True.intro⟩, step122140⟩, True.intro⟩, step122141⟩, True.intro⟩, step122142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74607 : Forces 14 118 12 [1,6,0,0,8,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74608 : Forces 14 118 12 [1,6,0,0,8,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step74609 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step39134 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step74604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74605⟩, step74606⟩, True.intro⟩, step74607⟩, True.intro⟩, step74608⟩, True.intro⟩, step74609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21041 : Forces 14 118 10 [1,6,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39129⟩, step39130⟩, True.intro⟩, step39131⟩, True.intro⟩, step39132⟩, True.intro⟩, step39133⟩, step39134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39135 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74610 : Forces 14 118 12 [1,6,10,0,8,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step74611 : Forces 14 118 12 [1,6,10,11,8,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x6cd5a8daa520e4c83143988),(377,p 0x6cd5a8caa520e4c83143988),(189,p 0x6cd5a8caa520e4c73143988),(94,p 0x366ad4553250722398a),(283,p 0x3662d4553250722398a),(283,p 0x3662d455325071e398a),(94,p 0x365ad455325071e398a)] ?_
  decide +kernel

theorem step122143 : Forces 14 118 13 [1,6,10,0,8,11,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122144 : Forces 14 118 13 [1,6,10,12,8,11,4,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step122145 : Forces 14 118 13 [1,6,10,0,8,11,4,12,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155103 : Forces 14 118 14 [1,6,10,0,8,11,4,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155104 : Forces 14 118 14 [1,6,10,13,8,11,4,0,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155105 : Forces 14 118 14 [1,6,10,0,8,11,4,13,12,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155106 : Forces 14 118 14 [1,6,10,0,8,11,4,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122146 : Forces 14 118 13 [1,6,10,0,8,11,4,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155105⟩, True.intro⟩, True.intro⟩, step155106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122147 : Forces 14 118 13 [1,6,10,0,8,11,4,0,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74612 : Forces 14 118 12 [1,6,10,0,8,11,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122145⟩, step122146⟩, True.intro⟩, step122147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122148 : Forces 14 118 13 [1,6,10,0,8,0,4,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122149 : Forces 14 118 13 [1,6,10,12,8,0,4,11,0,9,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122150 : Forces 14 118 13 [1,6,10,0,8,12,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155107 : Forces 14 118 14 [1,6,10,0,8,0,4,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155108 : Forces 14 118 14 [1,6,10,13,8,0,4,11,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155109 : Forces 14 118 14 [1,6,10,0,8,13,4,11,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155110 : Forces 14 118 14 [1,6,10,0,8,0,4,11,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122151 : Forces 14 118 13 [1,6,10,0,8,0,4,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155108⟩, True.intro⟩, step155109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122152 : Forces 14 118 13 [1,6,10,0,8,0,4,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74613 : Forces 14 118 12 [1,6,10,0,8,0,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122149⟩, True.intro⟩, step122150⟩, True.intro⟩, True.intro⟩, step122151⟩, True.intro⟩, step122152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122153 : Forces 14 118 13 [1,6,10,0,8,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122154 : Forces 14 118 13 [1,6,10,12,8,0,4,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122155 : Forces 14 118 13 [1,6,10,0,8,12,4,0,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122156 : Forces 14 118 13 [1,6,10,0,8,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122157 : Forces 14 118 13 [1,6,10,0,8,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74614 : Forces 14 118 12 [1,6,10,0,8,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step122153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122154⟩, True.intro⟩, step122155⟩, True.intro⟩, step122156⟩, True.intro⟩, True.intro⟩, step122157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74615 : Forces 14 118 12 [1,6,10,0,8,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39136 : Forces 14 118 11 [1,6,10,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74611⟩, True.intro⟩, step74612⟩, True.intro⟩, step74613⟩, step74614⟩, True.intro⟩, step74615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39137 : Forces 14 118 11 [1,6,0,10,8,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step74616 : Forces 14 118 12 [1,6,0,0,8,10,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step74617 : Forces 14 118 12 [1,6,11,0,8,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step74618 : Forces 14 118 12 [1,6,0,11,8,10,4,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a34518828c2),(417,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step122158 : Forces 14 118 13 [1,6,0,0,8,10,4,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step122159 : Forces 14 118 13 [1,6,12,0,8,10,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step122160 : Forces 14 118 13 [1,6,0,12,8,10,4,11,0,9,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122161 : Forces 14 118 13 [1,6,0,0,8,10,4,11,12,9,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1b356a1ab48f2c518828c2),(455,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step122162 : Forces 14 118 13 [1,6,0,0,8,10,4,11,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74619 : Forces 14 118 12 [1,6,0,0,8,10,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122159⟩, step122160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122161⟩, True.intro⟩, step122162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122163 : Forces 14 118 13 [1,6,0,0,8,10,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122164 : Forces 14 118 13 [1,6,12,0,8,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step122165 : Forces 14 118 13 [1,6,0,12,8,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122166 : Forces 14 118 13 [1,6,0,0,8,10,4,12,11,9,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1b356a1ab48f2c518828c2),(455,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step122167 : Forces 14 118 13 [1,6,0,0,8,10,4,0,11,9,12,3,2] [] Required := by
  refine priced 40 [(3,p 0x2a520e250610828f2c418820c2),(1,p 0x13250710830f2c418820c2),(4,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step74620 : Forces 14 118 12 [1,6,0,0,8,10,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step122163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122164⟩, step122165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122166⟩, True.intro⟩, True.intro⟩, step122167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74621 : Forces 14 118 12 [1,6,0,0,8,10,4,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39138 : Forces 14 118 11 [1,6,0,0,8,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74617⟩, step74618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74619⟩, step74620⟩, True.intro⟩, step74621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74622 : Forces 14 118 12 [1,6,0,0,8,0,4,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122168 : Forces 14 118 13 [1,6,11,0,8,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122169 : Forces 14 118 13 [1,6,11,12,8,0,4,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step155111 : Forces 14 118 14 [1,6,11,0,8,12,4,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155112 : Forces 14 118 14 [1,6,11,13,8,12,4,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step179393 : Forces 14 118 16 [1,6,11,0,8,12,4,10,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179394 : Forces 14 118 16 [1,6,11,15,8,12,4,10,13,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step179395 : Forces 14 118 16 [1,6,11,0,8,12,4,10,13,9,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step170921 : Forces 14 118 15 [1,6,11,0,8,12,4,10,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step179393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155113 : Forces 14 118 14 [1,6,11,0,8,12,4,10,13,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step170921
  decide +kernel

theorem step155114 : Forces 14 118 14 [1,6,11,0,8,12,4,10,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122170 : Forces 14 118 13 [1,6,11,0,8,12,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155113⟩, True.intro⟩, step155114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155115 : Forces 14 118 14 [1,6,11,0,8,0,4,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155116 : Forces 14 118 14 [1,6,11,13,8,0,4,10,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155117 : Forces 14 118 14 [1,6,11,0,8,13,4,10,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155118 : Forces 14 118 14 [1,6,11,0,8,0,4,10,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122171 : Forces 14 118 13 [1,6,11,0,8,0,4,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155116⟩, True.intro⟩, step155117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122172 : Forces 14 118 13 [1,6,11,0,8,0,4,10,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74623 : Forces 14 118 12 [1,6,11,0,8,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122169⟩, True.intro⟩, step122170⟩, True.intro⟩, True.intro⟩, step122171⟩, True.intro⟩, step122172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122173 : Forces 14 118 13 [1,6,0,11,8,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122174 : Forces 14 118 13 [1,6,12,11,8,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122175 : Forces 14 118 13 [1,6,0,11,8,12,4,10,0,9,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122176 : Forces 14 118 13 [1,6,0,11,8,0,4,10,12,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step155119 : Forces 14 118 14 [1,6,0,11,8,0,4,10,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155120 : Forces 14 118 14 [1,6,13,11,8,0,4,10,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step155121 : Forces 14 118 14 [1,6,0,11,8,13,4,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155122 : Forces 14 118 14 [1,6,0,11,8,0,4,10,13,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step122177 : Forces 14 118 13 [1,6,0,11,8,0,4,10,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step155119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155120⟩, True.intro⟩, True.intro⟩, step155121⟩, True.intro⟩, True.intro⟩, step155122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74624 : Forces 14 118 12 [1,6,0,11,8,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122174⟩, True.intro⟩, True.intro⟩, step122175⟩, True.intro⟩, True.intro⟩, step122176⟩, True.intro⟩, step122177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122178 : Forces 14 118 13 [1,6,0,0,8,11,4,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step122179 : Forces 14 118 13 [1,6,12,0,8,11,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step122180 : Forces 14 118 13 [1,6,0,12,8,11,4,10,0,9,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122181 : Forces 14 118 13 [1,6,0,0,8,11,4,10,12,9,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1b356a1ab48f2c518828c2),(455,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step122182 : Forces 14 118 13 [1,6,0,0,8,11,4,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74625 : Forces 14 118 12 [1,6,0,0,8,11,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122179⟩, step122180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122181⟩, True.intro⟩, step122182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122183 : Forces 14 118 13 [1,6,0,0,8,0,4,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step155123 : Forces 14 118 14 [1,6,12,0,8,0,4,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155124 : Forces 14 118 14 [1,6,12,13,8,0,4,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step155125 : Forces 14 118 14 [1,6,12,0,8,13,4,10,11,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step155126 : Forces 14 118 14 [1,6,12,0,8,0,4,10,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step122184 : Forces 14 118 13 [1,6,12,0,8,0,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step155123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155124⟩, True.intro⟩, step155125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122185 : Forces 14 118 13 [1,6,0,12,8,0,4,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122186 : Forces 14 118 13 [1,6,0,0,8,12,4,10,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122187 : Forces 14 118 13 [1,6,0,0,8,0,4,10,11,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step74626 : Forces 14 118 12 [1,6,0,0,8,0,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step122183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122184⟩, step122185⟩, True.intro⟩, step122186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74627 : Forces 14 118 12 [1,6,0,0,8,0,4,10,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39139 : Forces 14 118 11 [1,6,0,0,8,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74623⟩, step74624⟩, True.intro⟩, step74625⟩, True.intro⟩, True.intro⟩, step74626⟩, True.intro⟩, step74627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74628 : Forces 14 118 12 [1,6,0,0,8,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122188 : Forces 14 118 13 [1,6,11,0,8,0,4,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122189 : Forces 14 118 13 [1,6,11,12,8,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step155127 : Forces 14 118 14 [1,6,11,0,8,12,4,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155128 : Forces 14 118 14 [1,6,11,13,8,12,4,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step155129 : Forces 14 118 14 [1,6,11,0,8,12,4,13,10,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155130 : Forces 14 118 14 [1,6,11,0,8,12,4,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122190 : Forces 14 118 13 [1,6,11,0,8,12,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step155127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155129⟩, True.intro⟩, True.intro⟩, step155130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155131 : Forces 14 118 14 [1,6,11,0,8,0,4,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155132 : Forces 14 118 14 [1,6,11,13,8,0,4,12,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step155133 : Forces 14 118 14 [1,6,11,0,8,13,4,12,10,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step155134 : Forces 14 118 14 [1,6,11,0,8,0,4,12,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122191 : Forces 14 118 13 [1,6,11,0,8,0,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step155131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155132⟩, True.intro⟩, step155133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122192 : Forces 14 118 13 [1,6,11,0,8,0,4,0,10,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74629 : Forces 14 118 12 [1,6,11,0,8,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step122188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122189⟩, True.intro⟩, step122190⟩, True.intro⟩, step122191⟩, True.intro⟩, True.intro⟩, step122192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74630 : Forces 14 118 12 [1,6,0,11,8,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step74631 : Forces 14 118 12 [1,6,0,0,8,11,4,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step122193 : Forces 14 118 13 [1,6,0,0,8,0,4,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step122194 : Forces 14 118 13 [1,6,12,0,8,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122195 : Forces 14 118 13 [1,6,0,12,8,0,4,11,10,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122196 : Forces 14 118 13 [1,6,0,0,8,12,4,11,10,9,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x1b356a1ab48f2c518828c2),(455,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step122197 : Forces 14 118 13 [1,6,0,0,8,0,4,11,10,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74632 : Forces 14 118 12 [1,6,0,0,8,0,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step122193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122194⟩, step122195⟩, True.intro⟩, step122196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74633 : Forces 14 118 12 [1,6,0,0,8,0,4,0,10,9,11,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39140 : Forces 14 118 11 [1,6,0,0,8,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step74628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74629⟩, step74630⟩, True.intro⟩, step74631⟩, True.intro⟩, step74632⟩, True.intro⟩, True.intro⟩, step74633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39141 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,9,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21042 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39136⟩, step39137⟩, True.intro⟩, step39138⟩, True.intro⟩, step39139⟩, step39140⟩, True.intro⟩, step39141⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
