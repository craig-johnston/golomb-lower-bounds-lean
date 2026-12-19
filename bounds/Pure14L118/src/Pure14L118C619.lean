import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9303 : Forces 14 118 9 [1,0,0,7,0,3,0,0,5,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34823 : Forces 14 118 11 [1,8,0,7,0,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step34824 : Forces 14 118 11 [1,8,10,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(167,p 0x6db354936a94731320a40e51862883142),(166,p 0x6db35492aa9273111ca40c51852882942),(500,p 0x1b6cd524aa649cc3c62903146),(500,p 0xdae52924d320e61a3148)] ?_
  decide +kernel

theorem step34825 : Forces 14 118 11 [1,8,0,7,10,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 119 [(1,p 0x6db354932a94730939449c83c718838c2),(2,p 0x6db35492ea92730939441c834618830c2),(6,p 0x6db35492ea92730839439c834518828c2),(2,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step34826 : Forces 14 118 11 [1,8,0,7,0,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 101 [(2,p 0x6db354932520e29062641483c618830c2),(7,p 0x6db35492a4a0e25061e39482c418820c2),(4,p 0x6d72949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step34827 : Forces 14 118 11 [1,8,0,7,0,3,0,10,5,0,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x6db35491aa41528e62641483c618830c2),(208,p 0x6db314914a41324e61e314834418820c2),(521,p 0x6db2d4914a41324e61e31482c418820c2),(104,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step34828 : Forces 14 118 11 [1,8,0,7,0,3,0,0,5,10,0,4,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step66340 : Forces 14 118 12 [1,8,0,7,0,3,0,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step66341 : Forces 14 118 12 [1,8,11,7,0,3,0,0,5,0,10,4,2] [] Required := by
  refine priced 5002 [(54,p 0x1b35492a99273111ca40c51862883142),(430,p 0x6cd524aa649cc3c72903146),(215,p 0x2e52924d320e61a3148)] ?_
  decide +kernel

theorem step66342 : Forces 14 118 12 [1,8,0,7,11,3,0,0,5,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step66343 : Forces 14 118 12 [1,8,0,7,0,3,11,0,5,0,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step66344 : Forces 14 118 12 [1,8,0,7,0,3,0,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step66345 : Forces 14 118 12 [1,8,0,7,0,3,0,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step34829 : Forces 14 118 11 [1,8,0,7,0,3,0,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step66340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66341⟩, True.intro⟩, step66342⟩, True.intro⟩, step66343⟩, step66344⟩, True.intro⟩, step66345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18483 : Forces 14 118 10 [1,8,0,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34824⟩, True.intro⟩, step34825⟩, True.intro⟩, step34826⟩, step34827⟩, True.intro⟩, step34828⟩, step34829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9304 : Forces 14 118 9 [1,8,0,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18483
  decide +kernel

theorem step9305 : Forces 14 118 9 [1,0,8,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0xdb66a926d528e62641481ca31a3082),(653,p 0xdb66a9255324e61e394818a3122082),(217,p 0x6d7294926992730d18a4122082),(217,p 0x1b54a52499e39cc18a5122082),(435,p 0x21080a1082)] ?_
  decide +kernel

theorem step9306 : Forces 14 118 9 [1,0,0,7,8,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step9307 : Forces 14 118 9 [1,0,0,7,0,3,8,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(484,p 0xdb66a925ca41c4a0c4472906962882),(107,p 0xdb66a9254941c4a0c3c72906922082),(215,p 0xdb66a9254941c4a0c3c72904922082),(108,p 0xdb65a924c941c4a0c3c72904922082),(376,p 0xdae52924c941c4a0c3c62904922082)] ?_
  decide +kernel

theorem step9308 : Forces 14 118 9 [1,0,0,7,0,3,0,8,5,0,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0xdb66a9235482a51cc4c929079a3082),(218,p 0xdb66a922d482a49cc4472906962882),(652,p 0xdb65a9229482649cc3c62905922082),(435,p 0xb5ac38a1082),(217,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step9309 : Forces 14 118 9 [1,0,0,7,0,3,0,0,5,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step9310 : Forces 14 118 9 [1,0,0,7,0,3,0,0,5,0,8,4,2] [] Required := by
  refine priced 10002 [(154,p 0x6cd524daa51cc4c929079a3082),(461,p 0x6cd524aa649cc4472906922082),(462,p 0x6cc524aa649cc3c62906922082),(308,p 0x4c739c48a1082)] ?_
  decide +kernel

theorem step3885 : Forces 14 118 8 [1,0,0,7,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step9303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9304⟩, step9305⟩, True.intro⟩, step9306⟩, True.intro⟩, step9307⟩, step9308⟩, True.intro⟩, step9309⟩, step9310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3886 : Forces 14 118 8 [1,0,0,0,7,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(267,p 0x1b6cd524daa51cc24e51e69a3082),(333,p 0x1b6cd524ba649cc24e51e69a3082),(200,p 0x1b6cd524ba649cc24e51e6922082),(133,p 0x1b5ca5249a239cc1ce51238e1882),(134,p 0x1b5ca52499e39cc1ce51238e1882),(133,p 0x3652944cf1ce61238e1882)] ?_
  decide +kernel

theorem step3887 : Forces 14 118 8 [1,0,0,0,0,3,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(388,p 0x1b6cd524a94838941889e6922082),(583,p 0x1b6cd524a92838941889e6922082),(97,p 0x1b5ca524992838941879a4922082),(97,p 0x1b54a524992838841879648e1882),(194,p 0x1b54a524990838841869248e1882),(486,p 0x38a1082)] ?_
  decide +kernel

theorem step3888 : Forces 14 118 8 [1,0,0,0,0,3,0,7,5,0,0,4,2] [] Required := by
  refine priced 9999 [(276,p 0x1b6cd5246a9054a3989a269a3082),(277,p 0x1b6cd5246a9054a39899e69a3082),(230,p 0x1b6cb52452904c939879a4922082),(231,p 0xdaa529244839869248e1882),(184,p 0x36529444739869238e1882),(507,p 0x2d6b1238a1082)] ?_
  decide +kernel

theorem step3889 : Forces 14 118 8 [1,0,0,0,0,3,0,0,5,7,0,4,2] [] Required := by
  refine priced 10001 [(123,p 0x1b356a1ab49754a39889e6962882),(679,p 0x1b356a1ab49754939889e6962882),(124,p 0x1b356a1ab49754939889a4922082),(62,p 0x1b356a1ab4954c939879a4922082),(61,p 0x1ab59344739869238e1882)] ?_
  decide +kernel

theorem step3890 : Forces 14 118 8 [1,0,0,0,0,3,0,0,5,0,7,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa4954c939879a6922082),(1,p 0x133c739869238a1082)] ?_
  decide +kernel

end Pure14L118
