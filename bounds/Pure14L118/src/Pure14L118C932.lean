import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21708 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step40554 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40555 : Forces 14 118 11 [1,7,9,10,6,0,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step40556 : Forces 14 118 11 [1,7,9,0,6,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step77906 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77907 : Forces 14 118 12 [1,7,9,11,6,0,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step77908 : Forces 14 118 12 [1,7,9,0,6,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step125957 : Forces 14 118 13 [1,7,9,0,6,0,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125958 : Forces 14 118 13 [1,7,9,12,6,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125959 : Forces 14 118 13 [1,7,9,0,6,12,10,11,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c78c41852082902),(1,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step125960 : Forces 14 118 13 [1,7,9,0,6,0,10,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125961 : Forces 14 118 13 [1,7,9,0,6,0,10,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77909 : Forces 14 118 12 [1,7,9,0,6,0,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125958⟩, True.intro⟩, step125959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125960⟩, step125961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77910 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x366ad4356932520e4c931478c41852082902),(1,p 0x366ad435692a520e4c731468a41852082902)] ?_
  decide +kernel

theorem step77911 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40557 : Forces 14 118 11 [1,7,9,0,6,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77907⟩, True.intro⟩, step77908⟩, True.intro⟩, step77909⟩, True.intro⟩, step77910⟩, step77911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77912 : Forces 14 118 12 [1,7,9,0,6,0,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77913 : Forces 14 118 12 [1,7,9,11,6,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step77914 : Forces 14 118 12 [1,7,9,0,6,11,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77915 : Forces 14 118 12 [1,7,9,0,6,0,11,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48d520528e4c931478c41852082902),(357,p 0x36d9aa48b520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step77916 : Forces 14 118 12 [1,7,9,0,6,0,0,10,4,11,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step77917 : Forces 14 118 12 [1,7,9,0,6,0,0,10,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40558 : Forces 14 118 11 [1,7,9,0,6,0,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77913⟩, True.intro⟩, step77914⟩, step77915⟩, True.intro⟩, True.intro⟩, step77916⟩, step77917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40559 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x6cd5a86ad26d54c931478c41852082902),(637,p 0x6cd5a86ad25d54c831478c41852082902),(63,p 0x1b356a1ab4954cf1cc5162106)] ?_
  decide +kernel

theorem step40560 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x52944cf3463142108)] ?_
  decide +kernel

theorem step21709 : Forces 14 118 10 [1,7,9,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40555⟩, True.intro⟩, step40556⟩, step40557⟩, step40558⟩, True.intro⟩, step40559⟩, step40560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21710 : Forces 14 118 10 [1,7,0,9,6,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(462,p 0xdb66a925d54c9314398834518828c2),(307,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c7314398834518828c2),(77,p 0x6d529492699e318a2c418820c2),(231,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step40561 : Forces 14 118 11 [1,7,0,0,6,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77918 : Forces 14 118 12 [1,7,10,0,6,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77919 : Forces 14 118 12 [1,7,10,11,6,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step77920 : Forces 14 118 12 [1,7,10,0,6,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step77921 : Forces 14 118 12 [1,7,10,0,6,9,0,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step77922 : Forces 14 118 12 [1,7,10,0,6,9,0,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step77923 : Forces 14 118 12 [1,7,10,0,6,9,0,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(370,p 0x1b354932a92730939478c41862083102),(371,p 0x1b35492a992730939478c41852082902),(1111,p 0xa94a4933c73982108)] ?_
  decide +kernel

theorem step40562 : Forces 14 118 11 [1,7,10,0,6,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77919⟩, True.intro⟩, True.intro⟩, step77920⟩, step77921⟩, True.intro⟩, step77922⟩, step77923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40563 : Forces 14 118 11 [1,7,0,10,6,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step77924 : Forces 14 118 12 [1,7,0,0,6,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77925 : Forces 14 118 12 [1,7,11,0,6,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step77926 : Forces 14 118 12 [1,7,0,11,6,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step77927 : Forces 14 118 12 [1,7,0,0,6,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step77928 : Forces 14 118 12 [1,7,0,0,6,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125962 : Forces 14 118 13 [1,7,0,0,6,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125963 : Forces 14 118 13 [1,7,12,0,6,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step125964 : Forces 14 118 13 [1,7,0,12,6,9,10,0,4,0,11,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834518828c2),(1,p 0x6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step125965 : Forces 14 118 13 [1,7,0,0,6,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125966 : Forces 14 118 13 [1,7,0,0,6,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77929 : Forces 14 118 12 [1,7,0,0,6,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125963⟩, step125964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125965⟩, True.intro⟩, step125966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40564 : Forces 14 118 11 [1,7,0,0,6,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77925⟩, step77926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77927⟩, True.intro⟩, step77928⟩, step77929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40565 : Forces 14 118 11 [1,7,0,0,6,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x6db35491aa41524e612728f34618830c2),(351,p 0x36a94a4931ce60e728b1c318818c2),(175,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40566 : Forces 14 118 11 [1,7,0,0,6,9,0,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad26d528e612728f34618830c2),(500,p 0x6cd5a86ad25d524e610728f34518828c2),(333,p 0x6cd5a86ad255524e60e728d2c418820c2),(333,p 0x739c18c6)] ?_
  decide +kernel

theorem step40567 : Forces 14 118 11 [1,7,0,0,6,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21711 : Forces 14 118 10 [1,7,0,0,6,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40562⟩, step40563⟩, True.intro⟩, True.intro⟩, step40564⟩, step40565⟩, True.intro⟩, step40566⟩, step40567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40568 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step77930 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77931 : Forces 14 118 12 [1,7,10,11,6,0,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step77932 : Forces 14 118 12 [1,7,10,0,6,11,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77933 : Forces 14 118 12 [1,7,10,0,6,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48d520528e4c931478c41852082902),(357,p 0x36d9aa48b520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step77934 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x366ad4356932520e4c931478c41852082902),(1,p 0x366ad435692a520e4c731468a41852082902)] ?_
  decide +kernel

theorem step125967 : Forces 14 118 13 [1,7,10,0,6,0,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125968 : Forces 14 118 13 [1,7,10,12,6,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step125969 : Forces 14 118 13 [1,7,10,0,6,12,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step125970 : Forces 14 118 13 [1,7,10,0,6,0,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125971 : Forces 14 118 13 [1,7,10,0,6,0,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77935 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125968⟩, True.intro⟩, step125969⟩, True.intro⟩, step125970⟩, True.intro⟩, step125971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40569 : Forces 14 118 11 [1,7,10,0,6,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77931⟩, True.intro⟩, step77932⟩, True.intro⟩, step77933⟩, True.intro⟩, step77934⟩, step77935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77936 : Forces 14 118 12 [1,7,0,10,6,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77937 : Forces 14 118 12 [1,7,11,10,6,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step77938 : Forces 14 118 12 [1,7,0,10,6,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step77939 : Forces 14 118 12 [1,7,0,10,6,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x36d9aa48b520528e4c9314398834518828c2),(1,p 0x36d9aa48b520528e4c8314398834518828c2),(1,p 0x36d9aa48a520528e4c8314398834518828c2),(1,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step77940 : Forces 14 118 12 [1,7,0,10,6,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step77941 : Forces 14 118 12 [1,7,0,10,6,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step40570 : Forces 14 118 11 [1,7,0,10,6,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77937⟩, True.intro⟩, True.intro⟩, step77938⟩, True.intro⟩, step77939⟩, True.intro⟩, step77940⟩, step77941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77942 : Forces 14 118 12 [1,7,0,0,6,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77943 : Forces 14 118 12 [1,7,11,0,6,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step77944 : Forces 14 118 12 [1,7,0,11,6,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step77945 : Forces 14 118 12 [1,7,0,0,6,10,9,11,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step77946 : Forces 14 118 12 [1,7,0,0,6,10,9,0,4,11,0,3,2] [] Required := by
  refine priced 9997 [(241,p 0x366ad435692e520e290612828f34518828c2),(361,p 0x366ad435692a520e250610828f34518828c2),(482,p 0x1b356a1ab495290712830d2c418820c2)] ?_
  decide +kernel

theorem step77947 : Forces 14 118 12 [1,7,0,0,6,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step40571 : Forces 14 118 11 [1,7,0,0,6,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77943⟩, step77944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77945⟩, True.intro⟩, step77946⟩, step77947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40572 : Forces 14 118 11 [1,7,0,0,6,0,9,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40573 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step77948 : Forces 14 118 12 [1,7,0,0,6,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step125972 : Forces 14 118 13 [1,7,11,0,6,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125973 : Forces 14 118 13 [1,7,11,12,6,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step125974 : Forces 14 118 13 [1,7,11,0,6,12,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step172188 : Forces 14 118 15 [1,7,11,0,6,0,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step172189 : Forces 14 118 15 [1,7,11,14,6,0,9,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step172190 : Forces 14 118 15 [1,7,11,0,6,14,9,12,4,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x152949162106),(1,p 0x54a5242108)] ?_
  decide +kernel

theorem step172191 : Forces 14 118 15 [1,7,11,0,6,0,9,12,4,14,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step157330 : Forces 14 118 14 [1,7,11,0,6,0,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172189⟩, True.intro⟩, step172190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125975 : Forces 14 118 13 [1,7,11,0,6,0,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157330
  decide +kernel

theorem step125976 : Forces 14 118 13 [1,7,11,0,6,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step77949 : Forces 14 118 12 [1,7,11,0,6,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125973⟩, True.intro⟩, step125974⟩, True.intro⟩, step125975⟩, True.intro⟩, step125976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125977 : Forces 14 118 13 [1,7,0,11,6,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125978 : Forces 14 118 13 [1,7,12,11,6,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0x9420318c)] ?_
  decide +kernel

theorem step125979 : Forces 14 118 13 [1,7,0,11,6,12,9,0,4,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834518828c2),(1,p 0x6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step125980 : Forces 14 118 13 [1,7,0,11,6,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48b520528e4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step125981 : Forces 14 118 13 [1,7,0,11,6,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77950 : Forces 14 118 12 [1,7,0,11,6,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125978⟩, True.intro⟩, True.intro⟩, step125979⟩, True.intro⟩, step125980⟩, True.intro⟩, step125981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125982 : Forces 14 118 13 [1,7,0,0,6,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125983 : Forces 14 118 13 [1,7,12,0,6,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step125984 : Forces 14 118 13 [1,7,0,12,6,11,9,0,4,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834518828c2),(1,p 0x6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step125985 : Forces 14 118 13 [1,7,0,0,6,11,9,12,4,0,10,3,2] [] Required := by
  refine priced 5002 [(435,p 0x366a922d4814a38f34518828c2),(217,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step125986 : Forces 14 118 13 [1,7,0,0,6,11,9,0,4,12,10,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step77951 : Forces 14 118 12 [1,7,0,0,6,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125983⟩, step125984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125985⟩, True.intro⟩, step125986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77952 : Forces 14 118 12 [1,7,0,0,6,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77953 : Forces 14 118 12 [1,7,0,0,6,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40574 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77949⟩, step77950⟩, True.intro⟩, step77951⟩, True.intro⟩, step77952⟩, True.intro⟩, step77953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21712 : Forces 14 118 10 [1,7,0,0,6,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40569⟩, step40570⟩, True.intro⟩, step40571⟩, True.intro⟩, step40572⟩, True.intro⟩, step40573⟩, step40574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21713 : Forces 14 118 10 [1,7,0,0,6,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9235482a992628f34618830c2),(334,p 0xdb66a9235482a992628f34518828c2),(666,p 0x6d529492678c628b24318818c2)] ?_
  decide +kernel

theorem step21714 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a4daaa92628f34518828c2),(1,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0xd9ab50d5a4aaa98e628d2c518828c2),(2,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40575 : Forces 14 118 11 [1,7,0,0,6,0,0,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step40576 : Forces 14 118 11 [1,7,10,0,6,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a52924cf3463142908)] ?_
  decide +kernel

theorem step40577 : Forces 14 118 11 [1,7,0,10,6,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0x366a925d54c8314398834518828c2),(238,p 0x366a9255344731431882c518828c2),(715,p 0x4cf34631418c6)] ?_
  decide +kernel

theorem step77954 : Forces 14 118 12 [1,7,0,0,6,10,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77955 : Forces 14 118 12 [1,7,11,0,6,10,0,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c73982908)] ?_
  decide +kernel

theorem step77956 : Forces 14 118 12 [1,7,0,11,6,10,0,0,4,0,9,3,2] [] Required := by
  refine priced 10004 [(312,p 0x1b354932a92730939441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492a992730839439c834518828c2),(312,p 0x2239ce)] ?_
  decide +kernel

theorem step157331 : Forces 14 118 14 [1,7,0,0,6,10,11,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157332 : Forces 14 118 14 [1,7,13,0,6,10,11,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step157333 : Forces 14 118 14 [1,7,0,13,6,10,11,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(1,p 0x6cd524d9483894184a0a34518828c2),(3,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step157334 : Forces 14 118 14 [1,7,0,0,6,10,11,13,4,0,9,3,2] [] Required := by
  refine priced 9997 [(714,p 0x366a92354814a38f34518828c2),(715,p 0x294a1218c6),(1428,p 0x1218c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step157335 : Forces 14 118 14 [1,7,0,0,6,10,11,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step125987 : Forces 14 118 13 [1,7,0,0,6,10,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157332⟩, step157333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157334⟩, True.intro⟩, step157335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77957 : Forces 14 118 12 [1,7,0,0,6,10,11,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125987
  decide +kernel

theorem step77958 : Forces 14 118 12 [1,7,0,0,6,10,0,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(81,p 0x1b35491aa41728e612728d34518828c2),(569,p 0x1b35491aa41524e612728d34518828c2),(82,p 0x1b35491aa41524e610728d2c418820c2),(325,p 0x294a1073891c318818c2),(1951,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step77959 : Forces 14 118 12 [1,7,0,0,6,10,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step40578 : Forces 14 118 11 [1,7,0,0,6,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77955⟩, step77956⟩, True.intro⟩, True.intro⟩, step77957⟩, step77958⟩, True.intro⟩, step77959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77960 : Forces 14 118 12 [1,7,0,0,6,0,10,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step157336 : Forces 14 118 14 [1,7,11,0,6,0,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step157337 : Forces 14 118 14 [1,7,11,13,6,0,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157338 : Forces 14 118 14 [1,7,11,0,6,13,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step180110 : Forces 14 118 16 [1,7,11,0,6,0,10,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step184499 : Forces 14 118 17 [1,7,11,15,6,0,10,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184500 : Forces 14 118 17 [1,7,11,15,6,16,10,13,4,0,9,3,2] [] Required := by
  refine collision 1 5 5 8 39 ?_
  decide +kernel

theorem step184501 : Forces 14 118 17 [1,7,11,15,6,0,10,13,4,16,9,3,2] [] Required := by
  refine collision 0 4 8 13 34 ?_
  decide +kernel

theorem step180111 : Forces 14 118 16 [1,7,11,15,6,0,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184502 : Forces 14 118 17 [1,7,11,0,6,15,10,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c78c41852082902),(2,p 0xd94a48a52068841842082102),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step184503 : Forces 14 118 17 [1,7,11,16,6,15,10,13,4,0,9,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184504 : Forces 14 118 17 [1,7,11,0,6,15,10,13,4,16,9,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step180112 : Forces 14 118 16 [1,7,11,0,6,15,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180113 : Forces 14 118 16 [1,7,11,0,6,0,10,13,4,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step172192 : Forces 14 118 15 [1,7,11,0,6,0,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180111⟩, True.intro⟩, step180112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157339 : Forces 14 118 14 [1,7,11,0,6,0,10,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172192
  decide +kernel

theorem step157340 : Forces 14 118 14 [1,7,11,0,6,0,10,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step125988 : Forces 14 118 13 [1,7,11,0,6,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157337⟩, True.intro⟩, step157338⟩, True.intro⟩, step157339⟩, True.intro⟩, step157340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77961 : Forces 14 118 12 [1,7,11,0,6,0,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125988
  decide +kernel

theorem step77962 : Forces 14 118 12 [1,7,0,11,6,0,10,0,4,0,9,3,2] [] Required := by
  refine priced 5001 [(119,p 0x1b354932520e4c9314398834518828c2),(357,p 0x1b35492a4a0e4c831439882c518828c2),(40,p 0x1b35492a4a0e44731431882c518828c2),(238,p 0x12840631818c6)] ?_
  decide +kernel

theorem step157341 : Forces 14 118 14 [1,7,0,0,6,11,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157342 : Forces 14 118 14 [1,7,13,0,6,11,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step157343 : Forces 14 118 14 [1,7,0,13,6,11,10,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(1,p 0x6cd524d9483894184a0a34518828c2),(3,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step157344 : Forces 14 118 14 [1,7,0,0,6,11,10,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step157345 : Forces 14 118 14 [1,7,0,0,6,11,10,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step125989 : Forces 14 118 13 [1,7,0,0,6,11,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157342⟩, step157343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157344⟩, True.intro⟩, step157345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77963 : Forces 14 118 12 [1,7,0,0,6,11,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125989
  decide +kernel

theorem step77964 : Forces 14 118 12 [1,7,0,0,6,0,10,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa40a51c992628f2c518828c2),(666,p 0x54a52468c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step77965 : Forces 14 118 12 [1,7,0,0,6,0,10,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step40579 : Forces 14 118 11 [1,7,0,0,6,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77961⟩, step77962⟩, True.intro⟩, step77963⟩, True.intro⟩, step77964⟩, True.intro⟩, step77965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40580 : Forces 14 118 11 [1,7,0,0,6,0,0,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40581 : Forces 14 118 11 [1,7,0,0,6,0,0,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21715 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40576⟩, step40577⟩, True.intro⟩, step40578⟩, step40579⟩, step40580⟩, True.intro⟩, step40581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11654 : Forces 14 118 9 [1,7,0,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21709⟩, step21710⟩, True.intro⟩, step21711⟩, step21712⟩, step21713⟩, True.intro⟩, step21714⟩, step21715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4912 : Forces 14 118 8 [1,7,0,0,6,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11654
  decide +kernel

end Pure14L118
