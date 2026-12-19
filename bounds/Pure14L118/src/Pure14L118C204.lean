import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27556 : Forces 14 118 11 [1,3,0,0,5,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50926 : Forces 14 118 12 [1,3,10,0,5,0,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step50927 : Forces 14 118 12 [1,3,10,11,5,0,0,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50928 : Forces 14 118 12 [1,3,10,0,5,11,0,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89574 : Forces 14 118 13 [1,3,10,0,5,0,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89575 : Forces 14 118 13 [1,3,10,12,5,0,11,7,9,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89576 : Forces 14 118 13 [1,3,10,0,5,12,11,7,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step173947 : Forces 14 118 16 [1,3,10,0,5,0,11,7,9,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173948 : Forces 14 118 16 [1,3,10,15,5,0,11,7,9,12,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step184976 : Forces 14 118 18 [1,3,10,0,5,15,11,7,9,12,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184977 : Forces 14 118 18 [1,3,10,17,5,15,11,7,9,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184978 : Forces 14 118 18 [1,3,10,0,5,15,11,7,9,12,17,6,2] [] Required := by
  refine collision 4 8 8 11 38 ?_
  decide +kernel

theorem step180936 : Forces 14 118 17 [1,3,10,0,5,15,11,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step184976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173949 : Forces 14 118 16 [1,3,10,0,5,15,11,7,9,12,0,6,2] [] Required := by
  refine advance 7 9 ?_ step180936
  decide +kernel

theorem step173950 : Forces 14 118 16 [1,3,10,0,5,0,11,7,9,12,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161335 : Forces 14 118 15 [1,3,10,0,5,0,11,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step173947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173948⟩, True.intro⟩, step173949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134260 : Forces 14 118 14 [1,3,10,0,5,0,11,7,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161335
  decide +kernel

theorem step89577 : Forces 14 118 13 [1,3,10,0,5,0,11,7,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134260
  decide +kernel

theorem step89578 : Forces 14 118 13 [1,3,10,0,5,0,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50929 : Forces 14 118 12 [1,3,10,0,5,0,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89575⟩, True.intro⟩, step89576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89577⟩, step89578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89579 : Forces 14 118 13 [1,3,10,0,5,0,0,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89580 : Forces 14 118 13 [1,3,10,12,5,0,0,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 27 ?_
  decide +kernel

theorem step89581 : Forces 14 118 13 [1,3,10,0,5,12,0,7,9,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step173951 : Forces 14 118 16 [1,3,10,0,5,0,12,7,9,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173952 : Forces 14 118 16 [1,3,10,15,5,0,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173953 : Forces 14 118 16 [1,3,10,0,5,15,12,7,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173954 : Forces 14 118 16 [1,3,10,0,5,0,12,7,9,11,15,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step161336 : Forces 14 118 15 [1,3,10,0,5,0,12,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step173951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173952⟩, True.intro⟩, step173953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134261 : Forces 14 118 14 [1,3,10,0,5,0,12,7,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161336
  decide +kernel

theorem step89582 : Forces 14 118 13 [1,3,10,0,5,0,12,7,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134261
  decide +kernel

theorem step89583 : Forces 14 118 13 [1,3,10,0,5,0,0,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50930 : Forces 14 118 12 [1,3,10,0,5,0,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step89579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89580⟩, True.intro⟩, step89581⟩, step89582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50931 : Forces 14 118 12 [1,3,10,0,5,0,0,7,9,0,11,6,2] [] Required := by
  refine priced 9996 [(175,p 0x1b35491aa4154c931478c41862083102),(351,p 0x1b35491aa4154c831468a41852082902),(351,p 0xb94a4913463142908),(1755,p 0x14a5113463142908),(350,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step27557 : Forces 14 118 11 [1,3,10,0,5,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50927⟩, True.intro⟩, step50928⟩, step50929⟩, True.intro⟩, True.intro⟩, step50930⟩, step50931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50932 : Forces 14 118 12 [1,3,0,10,5,0,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step50933 : Forces 14 118 12 [1,3,11,10,5,0,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step50934 : Forces 14 118 12 [1,3,0,10,5,11,0,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89584 : Forces 14 118 13 [1,3,0,10,5,0,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89585 : Forces 14 118 13 [1,3,12,10,5,0,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89586 : Forces 14 118 13 [1,3,0,10,5,12,11,7,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89587 : Forces 14 118 13 [1,3,0,10,5,0,11,7,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89588 : Forces 14 118 13 [1,3,0,10,5,0,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50935 : Forces 14 118 12 [1,3,0,10,5,0,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89585⟩, True.intro⟩, True.intro⟩, step89586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89587⟩, step89588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50936 : Forces 14 118 12 [1,3,0,10,5,0,0,7,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step89589 : Forces 14 118 13 [1,3,0,10,5,0,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step89590 : Forces 14 118 13 [1,3,12,10,5,0,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89591 : Forces 14 118 13 [1,3,0,10,5,12,0,7,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step89592 : Forces 14 118 13 [1,3,0,10,5,0,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step89593 : Forces 14 118 13 [1,3,0,10,5,0,0,7,9,12,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step50937 : Forces 14 118 12 [1,3,0,10,5,0,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step89589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89590⟩, True.intro⟩, True.intro⟩, step89591⟩, step89592⟩, True.intro⟩, True.intro⟩, step89593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27558 : Forces 14 118 11 [1,3,0,10,5,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50933⟩, True.intro⟩, True.intro⟩, step50934⟩, step50935⟩, True.intro⟩, True.intro⟩, step50936⟩, step50937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50938 : Forces 14 118 12 [1,3,0,0,5,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step50939 : Forces 14 118 12 [1,3,11,0,5,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50940 : Forces 14 118 12 [1,3,0,11,5,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step89594 : Forces 14 118 13 [1,3,0,0,5,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step89595 : Forces 14 118 13 [1,3,12,0,5,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89596 : Forces 14 118 13 [1,3,0,12,5,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89597 : Forces 14 118 13 [1,3,0,0,5,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89598 : Forces 14 118 13 [1,3,0,0,5,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50941 : Forces 14 118 12 [1,3,0,0,5,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89595⟩, step89596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89597⟩, step89598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50942 : Forces 14 118 12 [1,3,0,0,5,10,0,7,9,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step89599 : Forces 14 118 13 [1,3,0,0,5,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step89600 : Forces 14 118 13 [1,3,12,0,5,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89601 : Forces 14 118 13 [1,3,0,12,5,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89602 : Forces 14 118 13 [1,3,0,0,5,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step89603 : Forces 14 118 13 [1,3,0,0,5,10,0,7,9,12,11,6,2] [] Required := by
  refine priced 10003 [(180,p 0x1728e614729134618830c2),(541,p 0x1524e612728f34618830c2),(450,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step50943 : Forces 14 118 12 [1,3,0,0,5,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step89599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89600⟩, step89601⟩, True.intro⟩, True.intro⟩, step89602⟩, True.intro⟩, True.intro⟩, step89603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27559 : Forces 14 118 11 [1,3,0,0,5,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50939⟩, step50940⟩, True.intro⟩, True.intro⟩, step50941⟩, True.intro⟩, True.intro⟩, step50942⟩, step50943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50944 : Forces 14 118 12 [1,3,0,0,5,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89604 : Forces 14 118 13 [1,3,11,0,5,0,10,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89605 : Forces 14 118 13 [1,3,11,12,5,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step89606 : Forces 14 118 13 [1,3,11,0,5,12,10,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134262 : Forces 14 118 14 [1,3,11,0,5,0,10,7,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134263 : Forces 14 118 14 [1,3,11,13,5,0,10,7,9,12,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step134264 : Forces 14 118 14 [1,3,11,0,5,13,10,7,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step134265 : Forces 14 118 14 [1,3,11,0,5,0,10,7,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89607 : Forces 14 118 13 [1,3,11,0,5,0,10,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step134262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134263⟩, True.intro⟩, step134264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89608 : Forces 14 118 13 [1,3,11,0,5,0,10,7,9,0,12,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step50945 : Forces 14 118 12 [1,3,11,0,5,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89605⟩, True.intro⟩, step89606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89607⟩, step89608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50946 : Forces 14 118 12 [1,3,0,11,5,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50947 : Forces 14 118 12 [1,3,0,0,5,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89609 : Forces 14 118 13 [1,3,0,0,5,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89610 : Forces 14 118 13 [1,3,12,0,5,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89611 : Forces 14 118 13 [1,3,0,12,5,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89612 : Forces 14 118 13 [1,3,0,0,5,12,10,7,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step89613 : Forces 14 118 13 [1,3,0,0,5,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50948 : Forces 14 118 12 [1,3,0,0,5,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step89609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89610⟩, step89611⟩, True.intro⟩, step89612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50949 : Forces 14 118 12 [1,3,0,0,5,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27560 : Forces 14 118 11 [1,3,0,0,5,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50945⟩, step50946⟩, True.intro⟩, step50947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50948⟩, step50949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50950 : Forces 14 118 12 [1,3,0,0,5,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step89614 : Forces 14 118 13 [1,3,11,0,5,0,0,7,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89615 : Forces 14 118 13 [1,3,11,12,5,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step89616 : Forces 14 118 13 [1,3,11,0,5,12,0,7,9,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89617 : Forces 14 118 13 [1,3,11,0,5,0,12,7,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89618 : Forces 14 118 13 [1,3,11,0,5,0,0,7,9,10,12,6,2] [] Required := by
  refine priced 10001 [(248,p 0x154c931478c41862082902),(249,p 0x154c931478a41852082902),(404,p 0x1344831468a41852082902),(341,p 0x113c73142908),(93,p 0x113c63142908),(31,p 0x113463142108)] ?_
  decide +kernel

theorem step50951 : Forces 14 118 12 [1,3,11,0,5,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step89614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89615⟩, True.intro⟩, step89616⟩, step89617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50952 : Forces 14 118 12 [1,3,0,11,5,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50953 : Forces 14 118 12 [1,3,0,0,5,11,0,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89619 : Forces 14 118 13 [1,3,0,0,5,0,11,7,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89620 : Forces 14 118 13 [1,3,12,0,5,0,11,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89621 : Forces 14 118 13 [1,3,0,12,5,0,11,7,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89622 : Forces 14 118 13 [1,3,0,0,5,12,11,7,9,10,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89623 : Forces 14 118 13 [1,3,0,0,5,0,11,7,9,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50954 : Forces 14 118 12 [1,3,0,0,5,0,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step89619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89620⟩, step89621⟩, True.intro⟩, step89622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50955 : Forces 14 118 12 [1,3,0,0,5,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27561 : Forces 14 118 11 [1,3,0,0,5,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step50950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50951⟩, step50952⟩, True.intro⟩, step50953⟩, step50954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27562 : Forces 14 118 11 [1,3,0,0,5,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14444 : Forces 14 118 10 [1,3,0,0,5,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step27556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27557⟩, step27558⟩, True.intro⟩, step27559⟩, step27560⟩, True.intro⟩, True.intro⟩, step27561⟩, step27562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27563 : Forces 14 118 11 [1,3,0,0,5,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50956 : Forces 14 118 12 [1,3,10,0,5,0,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step50957 : Forces 14 118 12 [1,3,10,11,5,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step89624 : Forces 14 118 13 [1,3,10,0,5,11,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step89625 : Forces 14 118 13 [1,3,10,12,5,11,0,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173955 : Forces 14 118 16 [1,3,10,0,5,11,12,7,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173956 : Forces 14 118 16 [1,3,10,15,5,11,12,7,0,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step184979 : Forces 14 118 18 [1,3,10,0,5,11,12,7,15,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184980 : Forces 14 118 18 [1,3,10,17,5,11,12,7,15,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step184981 : Forces 14 118 18 [1,3,10,0,5,11,12,7,15,9,17,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step180937 : Forces 14 118 17 [1,3,10,0,5,11,12,7,15,9,0,6,2] [] Required := by
  refine splitGap ?_ step184979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173957 : Forces 14 118 16 [1,3,10,0,5,11,12,7,15,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180937
  decide +kernel

theorem step173958 : Forces 14 118 16 [1,3,10,0,5,11,12,7,0,9,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step161337 : Forces 14 118 15 [1,3,10,0,5,11,12,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step173955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173957⟩, True.intro⟩, step173958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134266 : Forces 14 118 14 [1,3,10,0,5,11,12,7,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161337
  decide +kernel

theorem step89626 : Forces 14 118 13 [1,3,10,0,5,11,12,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134266
  decide +kernel

theorem step173959 : Forces 14 118 16 [1,3,10,0,5,11,0,7,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173960 : Forces 14 118 16 [1,3,10,15,5,11,0,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step184982 : Forces 14 118 18 [1,3,10,0,5,11,15,7,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184983 : Forces 14 118 18 [1,3,10,17,5,11,15,7,12,9,0,6,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step184984 : Forces 14 118 18 [1,3,10,0,5,11,15,7,12,9,17,6,2] [] Required := by
  refine collision 6 9 9 13 34 ?_
  decide +kernel

theorem step180938 : Forces 14 118 17 [1,3,10,0,5,11,15,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step184982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173961 : Forces 14 118 16 [1,3,10,0,5,11,15,7,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180938
  decide +kernel

theorem step173962 : Forces 14 118 16 [1,3,10,0,5,11,0,7,12,9,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161338 : Forces 14 118 15 [1,3,10,0,5,11,0,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step173959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173960⟩, True.intro⟩, True.intro⟩, step173961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134267 : Forces 14 118 14 [1,3,10,0,5,11,0,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161338
  decide +kernel

theorem step89627 : Forces 14 118 13 [1,3,10,0,5,11,0,7,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134267
  decide +kernel

theorem step173963 : Forces 14 118 16 [1,3,10,0,5,11,0,7,0,9,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step173964 : Forces 14 118 16 [1,3,10,15,5,11,0,7,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step173965 : Forces 14 118 16 [1,3,10,0,5,11,15,7,0,9,12,6,2] [] Required := by
  refine priced 9 [(1,p 0xb94940949c68a41852082902),(3,p 0x4a52)] ?_
  decide +kernel

theorem step184985 : Forces 14 118 18 [1,3,10,0,5,11,0,7,15,9,12,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step184986 : Forces 14 118 18 [1,3,10,17,5,11,0,7,15,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step184987 : Forces 14 118 18 [1,3,10,0,5,11,17,7,15,9,12,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step180939 : Forces 14 118 17 [1,3,10,0,5,11,0,7,15,9,12,6,2] [] Required := by
  refine splitGap ?_ step184985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184986⟩, True.intro⟩, True.intro⟩, step184987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173966 : Forces 14 118 16 [1,3,10,0,5,11,0,7,15,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step180939
  decide +kernel

theorem step161339 : Forces 14 118 15 [1,3,10,0,5,11,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step173963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173964⟩, True.intro⟩, True.intro⟩, step173965⟩, True.intro⟩, step173966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134268 : Forces 14 118 14 [1,3,10,0,5,11,0,7,0,9,12,6,2] [] Required := by
  refine advance 0 3 ?_ step161339
  decide +kernel

theorem step89628 : Forces 14 118 13 [1,3,10,0,5,11,0,7,0,9,12,6,2] [] Required := by
  refine advance 1 3 ?_ step134268
  decide +kernel

theorem step50958 : Forces 14 118 12 [1,3,10,0,5,11,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89625⟩, True.intro⟩, True.intro⟩, step89626⟩, True.intro⟩, step89627⟩, True.intro⟩, step89628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89629 : Forces 14 118 13 [1,3,10,0,5,0,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89630 : Forces 14 118 13 [1,3,10,12,5,0,11,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step173967 : Forces 14 118 16 [1,3,10,0,5,12,11,7,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173968 : Forces 14 118 16 [1,3,10,15,5,12,11,7,0,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step180940 : Forces 14 118 17 [1,3,10,0,5,12,11,7,15,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180941 : Forces 14 118 17 [1,3,10,16,5,12,11,7,15,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step180942 : Forces 14 118 17 [1,3,10,0,5,12,11,7,15,9,16,6,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step173969 : Forces 14 118 16 [1,3,10,0,5,12,11,7,15,9,0,6,2] [] Required := by
  refine splitGap ?_ step180940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173970 : Forces 14 118 16 [1,3,10,0,5,12,11,7,0,9,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step161340 : Forces 14 118 15 [1,3,10,0,5,12,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step173967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173969⟩, True.intro⟩, step173970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134269 : Forces 14 118 14 [1,3,10,0,5,12,11,7,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161340
  decide +kernel

theorem step89631 : Forces 14 118 13 [1,3,10,0,5,12,11,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134269
  decide +kernel

theorem step173971 : Forces 14 118 16 [1,3,10,0,5,0,11,7,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173972 : Forces 14 118 16 [1,3,10,15,5,0,11,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step180943 : Forces 14 118 17 [1,3,10,0,5,15,11,7,12,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180944 : Forces 14 118 17 [1,3,10,16,5,15,11,7,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180945 : Forces 14 118 17 [1,3,10,0,5,15,11,7,12,9,16,6,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step173973 : Forces 14 118 16 [1,3,10,0,5,15,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step180943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173974 : Forces 14 118 16 [1,3,10,0,5,0,11,7,12,9,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161341 : Forces 14 118 15 [1,3,10,0,5,0,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step173971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173972⟩, True.intro⟩, step173973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134270 : Forces 14 118 14 [1,3,10,0,5,0,11,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161341
  decide +kernel

theorem step89632 : Forces 14 118 13 [1,3,10,0,5,0,11,7,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134270
  decide +kernel

theorem step89633 : Forces 14 118 13 [1,3,10,0,5,0,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50959 : Forces 14 118 12 [1,3,10,0,5,0,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89630⟩, True.intro⟩, step89631⟩, True.intro⟩, True.intro⟩, step89632⟩, True.intro⟩, step89633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89634 : Forces 14 118 13 [1,3,10,0,5,0,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89635 : Forces 14 118 13 [1,3,10,12,5,0,0,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 27 ?_
  decide +kernel

theorem step173975 : Forces 14 118 16 [1,3,10,0,5,12,0,7,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173976 : Forces 14 118 16 [1,3,10,15,5,12,0,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173977 : Forces 14 118 16 [1,3,10,0,5,12,15,7,11,9,0,6,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step180946 : Forces 14 118 17 [1,3,10,0,5,12,0,7,11,9,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step180947 : Forces 14 118 17 [1,3,10,16,5,12,0,7,11,9,15,6,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step180948 : Forces 14 118 17 [1,3,10,0,5,12,16,7,11,9,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step173978 : Forces 14 118 16 [1,3,10,0,5,12,0,7,11,9,15,6,2] [] Required := by
  refine splitGap ?_ step180946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180947⟩, True.intro⟩, True.intro⟩, step180948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161342 : Forces 14 118 15 [1,3,10,0,5,12,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step173975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173976⟩, True.intro⟩, True.intro⟩, step173977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134271 : Forces 14 118 14 [1,3,10,0,5,12,0,7,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161342
  decide +kernel

theorem step89636 : Forces 14 118 13 [1,3,10,0,5,12,0,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134271
  decide +kernel

theorem step173979 : Forces 14 118 16 [1,3,10,0,5,0,12,7,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173980 : Forces 14 118 16 [1,3,10,15,5,0,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173981 : Forces 14 118 16 [1,3,10,0,5,15,12,7,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173982 : Forces 14 118 16 [1,3,10,0,5,0,12,7,11,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step161343 : Forces 14 118 15 [1,3,10,0,5,0,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step173979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173980⟩, True.intro⟩, step173981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134272 : Forces 14 118 14 [1,3,10,0,5,0,12,7,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161343
  decide +kernel

theorem step89637 : Forces 14 118 13 [1,3,10,0,5,0,12,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134272
  decide +kernel

theorem step89638 : Forces 14 118 13 [1,3,10,0,5,0,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50960 : Forces 14 118 12 [1,3,10,0,5,0,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89635⟩, True.intro⟩, step89636⟩, step89637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50961 : Forces 14 118 12 [1,3,10,0,5,0,0,7,0,9,11,6,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step27564 : Forces 14 118 11 [1,3,10,0,5,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50957⟩, True.intro⟩, step50958⟩, step50959⟩, True.intro⟩, step50960⟩, True.intro⟩, step50961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27565 : Forces 14 118 11 [1,3,0,10,5,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50962 : Forces 14 118 12 [1,3,0,0,5,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50963 : Forces 14 118 12 [1,3,11,0,5,10,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50964 : Forces 14 118 12 [1,3,0,11,5,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89639 : Forces 14 118 13 [1,3,0,0,5,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89640 : Forces 14 118 13 [1,3,12,0,5,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89641 : Forces 14 118 13 [1,3,0,12,5,10,11,7,0,9,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0xd9ab51b31281493894984a4a34618830c2),(222,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step89642 : Forces 14 118 13 [1,3,0,0,5,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89643 : Forces 14 118 13 [1,3,0,0,5,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50965 : Forces 14 118 12 [1,3,0,0,5,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89640⟩, step89641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89642⟩, True.intro⟩, step89643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89644 : Forces 14 118 13 [1,3,0,0,5,10,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step89645 : Forces 14 118 13 [1,3,12,0,5,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89646 : Forces 14 118 13 [1,3,0,12,5,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step89647 : Forces 14 118 13 [1,3,0,0,5,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step89648 : Forces 14 118 13 [1,3,0,0,5,10,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50966 : Forces 14 118 12 [1,3,0,0,5,10,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89645⟩, step89646⟩, True.intro⟩, True.intro⟩, step89647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89649 : Forces 14 118 13 [1,3,0,0,5,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89650 : Forces 14 118 13 [1,3,12,0,5,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89651 : Forces 14 118 13 [1,3,0,12,5,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89652 : Forces 14 118 13 [1,3,0,0,5,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step89653 : Forces 14 118 13 [1,3,0,0,5,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step50967 : Forces 14 118 12 [1,3,0,0,5,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step89649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89650⟩, step89651⟩, True.intro⟩, True.intro⟩, step89652⟩, True.intro⟩, step89653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27566 : Forces 14 118 11 [1,3,0,0,5,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50963⟩, step50964⟩, True.intro⟩, True.intro⟩, step50965⟩, True.intro⟩, step50966⟩, True.intro⟩, step50967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50968 : Forces 14 118 12 [1,3,0,0,5,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89654 : Forces 14 118 13 [1,3,11,0,5,0,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89655 : Forces 14 118 13 [1,3,11,12,5,0,10,7,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89656 : Forces 14 118 13 [1,3,11,0,5,12,10,7,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134273 : Forces 14 118 14 [1,3,11,0,5,0,10,7,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134274 : Forces 14 118 14 [1,3,11,13,5,0,10,7,12,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step134275 : Forces 14 118 14 [1,3,11,0,5,13,10,7,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step134276 : Forces 14 118 14 [1,3,11,0,5,0,10,7,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89657 : Forces 14 118 13 [1,3,11,0,5,0,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step134273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134274⟩, True.intro⟩, step134275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134277 : Forces 14 118 14 [1,3,11,0,5,0,10,7,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step134278 : Forces 14 118 14 [1,3,11,13,5,0,10,7,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134279 : Forces 14 118 14 [1,3,11,0,5,13,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134280 : Forces 14 118 14 [1,3,11,0,5,0,10,7,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step89658 : Forces 14 118 13 [1,3,11,0,5,0,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step134277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134278⟩, True.intro⟩, step134279⟩, True.intro⟩, True.intro⟩, step134280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50969 : Forces 14 118 12 [1,3,11,0,5,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89655⟩, True.intro⟩, step89656⟩, True.intro⟩, True.intro⟩, step89657⟩, True.intro⟩, step89658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89659 : Forces 14 118 13 [1,3,0,11,5,0,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step89660 : Forces 14 118 13 [1,3,12,11,5,0,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step89661 : Forces 14 118 13 [1,3,0,11,5,12,10,7,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step89662 : Forces 14 118 13 [1,3,0,11,5,0,10,7,12,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step134281 : Forces 14 118 14 [1,3,0,11,5,0,10,7,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step134282 : Forces 14 118 14 [1,3,13,11,5,0,10,7,0,9,12,6,2] [] Required := by
  refine collision 2 5 9 13 29 ?_
  decide +kernel

theorem step134283 : Forces 14 118 14 [1,3,0,11,5,13,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134284 : Forces 14 118 14 [1,3,0,11,5,0,10,7,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step89663 : Forces 14 118 13 [1,3,0,11,5,0,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step134281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134282⟩, True.intro⟩, True.intro⟩, step134283⟩, True.intro⟩, True.intro⟩, step134284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50970 : Forces 14 118 12 [1,3,0,11,5,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89660⟩, True.intro⟩, True.intro⟩, step89661⟩, True.intro⟩, True.intro⟩, step89662⟩, True.intro⟩, step89663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89664 : Forces 14 118 13 [1,3,0,0,5,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89665 : Forces 14 118 13 [1,3,12,0,5,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89666 : Forces 14 118 13 [1,3,0,12,5,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89667 : Forces 14 118 13 [1,3,0,0,5,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89668 : Forces 14 118 13 [1,3,0,0,5,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step50971 : Forces 14 118 12 [1,3,0,0,5,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89665⟩, step89666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89667⟩, True.intro⟩, step89668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89669 : Forces 14 118 13 [1,3,0,0,5,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134285 : Forces 14 118 14 [1,3,12,0,5,0,10,7,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134286 : Forces 14 118 14 [1,3,12,13,5,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step134287 : Forces 14 118 14 [1,3,12,0,5,13,10,7,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step134288 : Forces 14 118 14 [1,3,12,0,5,0,10,7,11,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step89670 : Forces 14 118 13 [1,3,12,0,5,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134286⟩, True.intro⟩, step134287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89671 : Forces 14 118 13 [1,3,0,12,5,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89672 : Forces 14 118 13 [1,3,0,0,5,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step89673 : Forces 14 118 13 [1,3,0,0,5,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50972 : Forces 14 118 12 [1,3,0,0,5,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89670⟩, step89671⟩, True.intro⟩, step89672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50973 : Forces 14 118 12 [1,3,0,0,5,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27567 : Forces 14 118 11 [1,3,0,0,5,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50969⟩, step50970⟩, True.intro⟩, step50971⟩, True.intro⟩, True.intro⟩, step50972⟩, True.intro⟩, step50973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50974 : Forces 14 118 12 [1,3,0,0,5,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step89674 : Forces 14 118 13 [1,3,11,0,5,0,0,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89675 : Forces 14 118 13 [1,3,11,12,5,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step89676 : Forces 14 118 13 [1,3,11,0,5,12,0,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89677 : Forces 14 118 13 [1,3,11,0,5,0,12,7,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89678 : Forces 14 118 13 [1,3,11,0,5,0,0,7,10,9,12,6,2] [] Required := by
  refine priced 10001 [(248,p 0x154c931478c41862082902),(249,p 0x154c931478a41852082902),(404,p 0x1344831468a41852082902),(341,p 0x113c73142908),(93,p 0x113c63142908),(31,p 0x113463142108)] ?_
  decide +kernel

theorem step50975 : Forces 14 118 12 [1,3,11,0,5,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step89674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89675⟩, True.intro⟩, step89676⟩, step89677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50976 : Forces 14 118 12 [1,3,0,11,5,0,0,7,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step50977 : Forces 14 118 12 [1,3,0,0,5,11,0,7,10,9,0,6,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step89679 : Forces 14 118 13 [1,3,0,0,5,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134289 : Forces 14 118 14 [1,3,12,0,5,0,11,7,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134290 : Forces 14 118 14 [1,3,12,13,5,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step134291 : Forces 14 118 14 [1,3,12,0,5,13,11,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step134292 : Forces 14 118 14 [1,3,12,0,5,0,11,7,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step89680 : Forces 14 118 13 [1,3,12,0,5,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134290⟩, True.intro⟩, step134291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89681 : Forces 14 118 13 [1,3,0,12,5,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89682 : Forces 14 118 13 [1,3,0,0,5,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89683 : Forces 14 118 13 [1,3,0,0,5,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50978 : Forces 14 118 12 [1,3,0,0,5,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step89679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89680⟩, step89681⟩, True.intro⟩, step89682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50979 : Forces 14 118 12 [1,3,0,0,5,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27568 : Forces 14 118 11 [1,3,0,0,5,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step50974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50975⟩, step50976⟩, True.intro⟩, step50977⟩, step50978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50980 : Forces 14 118 12 [1,3,0,0,5,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50981 : Forces 14 118 12 [1,3,11,0,5,0,0,7,0,9,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step50982 : Forces 14 118 12 [1,3,0,11,5,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step50983 : Forces 14 118 12 [1,3,0,0,5,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step50984 : Forces 14 118 12 [1,3,0,0,5,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step50985 : Forces 14 118 12 [1,3,0,0,5,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step27569 : Forces 14 118 11 [1,3,0,0,5,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step50980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50981⟩, step50982⟩, True.intro⟩, step50983⟩, step50984⟩, True.intro⟩, step50985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14445 : Forces 14 118 10 [1,3,0,0,5,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step27563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27564⟩, step27565⟩, True.intro⟩, step27566⟩, step27567⟩, True.intro⟩, step27568⟩, True.intro⟩, step27569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27570 : Forces 14 118 11 [1,3,0,0,5,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step27571 : Forces 14 118 11 [1,3,10,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x36b94941344831468a41852082902),(1,p 0x2e99294113463142908),(1,p 0x55325281e318c),(1,p 0x1525291e318c)] ?_
  decide +kernel

theorem step27572 : Forces 14 118 11 [1,3,0,10,5,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27573 : Forces 14 118 11 [1,3,0,0,5,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step27574 : Forces 14 118 11 [1,3,0,0,5,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step27575 : Forces 14 118 11 [1,3,0,0,5,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step50986 : Forces 14 118 12 [1,3,0,0,5,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50987 : Forces 14 118 12 [1,3,11,0,5,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step89684 : Forces 14 118 13 [1,3,0,11,5,0,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step89685 : Forces 14 118 13 [1,3,12,11,5,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89686 : Forces 14 118 13 [1,3,0,11,5,12,0,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89687 : Forces 14 118 13 [1,3,0,11,5,0,12,7,0,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step89688 : Forces 14 118 13 [1,3,0,11,5,0,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50988 : Forces 14 118 12 [1,3,0,11,5,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step89684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89685⟩, True.intro⟩, True.intro⟩, step89686⟩, step89687⟩, True.intro⟩, step89688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89689 : Forces 14 118 13 [1,3,0,0,5,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89690 : Forces 14 118 13 [1,3,12,0,5,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89691 : Forces 14 118 13 [1,3,0,12,5,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89692 : Forces 14 118 13 [1,3,0,0,5,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step89693 : Forces 14 118 13 [1,3,0,0,5,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50989 : Forces 14 118 12 [1,3,0,0,5,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step89689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89690⟩, step89691⟩, True.intro⟩, True.intro⟩, step89692⟩, True.intro⟩, step89693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89694 : Forces 14 118 13 [1,3,0,0,5,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89695 : Forces 14 118 13 [1,3,12,0,5,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89696 : Forces 14 118 13 [1,3,0,12,5,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89697 : Forces 14 118 13 [1,3,0,0,5,12,11,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89698 : Forces 14 118 13 [1,3,0,0,5,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50990 : Forces 14 118 12 [1,3,0,0,5,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step89694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89695⟩, step89696⟩, True.intro⟩, step89697⟩, True.intro⟩, True.intro⟩, step89698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50991 : Forces 14 118 12 [1,3,0,0,5,0,0,7,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27576 : Forces 14 118 11 [1,3,0,0,5,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step50986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50987⟩, step50988⟩, True.intro⟩, step50989⟩, step50990⟩, True.intro⟩, step50991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14446 : Forces 14 118 10 [1,3,0,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step27570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27571⟩, step27572⟩, True.intro⟩, step27573⟩, step27574⟩, True.intro⟩, step27575⟩, step27576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14447 : Forces 14 118 10 [1,3,0,0,5,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
