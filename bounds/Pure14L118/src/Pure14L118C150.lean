import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2876 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755320c51e6962882),(2,p 0x36d94a4954d11cc51a4922082),(2,p 0xd94a51344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13647 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step26340 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step26341 : Forces 14 118 11 [1,7,9,10,6,0,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step26342 : Forces 14 118 11 [1,7,9,0,6,10,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step48695 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48696 : Forces 14 118 12 [1,7,9,11,6,0,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step48697 : Forces 14 118 12 [1,7,9,0,6,11,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step48698 : Forces 14 118 12 [1,7,9,0,6,0,10,11,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48d520528e4c931478c41852082902),(238,p 0x36d9aa48a520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step48699 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step48700 : Forces 14 118 12 [1,7,9,0,6,0,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26343 : Forces 14 118 11 [1,7,9,0,6,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48696⟩, True.intro⟩, step48697⟩, True.intro⟩, step48698⟩, True.intro⟩, step48699⟩, step48700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26344 : Forces 14 118 11 [1,7,9,0,6,0,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(345,p 0x6db35491aa4154c931478c41862083102),(345,p 0x6db354918a4154c931468c41852082902),(689,p 0xdaa52924cf18c5162106)] ?_
  decide +kernel

theorem step26345 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,10,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x6cd5a86ad26d554931478c41852082902),(282,p 0x6cd5a86ad25d54c831478c41852082902),(81,p 0x6cd5a86ad255344731468a41842082102),(242,p 0x1e318c)] ?_
  decide +kernel

theorem step26346 : Forces 14 118 11 [1,7,9,0,6,0,0,0,4,0,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a925534c731468a41852082902),(2,p 0x14a5133c63182108),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step13648 : Forces 14 118 10 [1,7,9,0,6,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26341⟩, True.intro⟩, step26342⟩, step26343⟩, step26344⟩, True.intro⟩, step26345⟩, step26346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13649 : Forces 14 118 10 [1,7,0,9,6,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(81,p 0xdb66a926d54c931449883c618830c2),(732,p 0xdb66a925d54c8314398834518828c2),(81,p 0xdb66a925534c8314398834518828c2),(82,p 0xdaa52924d33c631431882c418820c2),(244,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step13650 : Forces 14 118 10 [1,7,0,0,6,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10004 [(435,p 0xdb66a9265524e612728f34518828c2),(435,p 0xdb66a9255324e612728f34518828c2),(434,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step26347 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48701 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48702 : Forces 14 118 12 [1,7,10,11,6,0,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48703 : Forces 14 118 12 [1,7,10,0,6,11,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48704 : Forces 14 118 12 [1,7,10,0,6,0,9,11,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48d520528e4c931478c41852082902),(238,p 0x36d9aa48a520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step48705 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step86802 : Forces 14 118 13 [1,7,10,0,6,0,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step86803 : Forces 14 118 13 [1,7,10,12,6,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step86804 : Forces 14 118 13 [1,7,10,0,6,12,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86805 : Forces 14 118 13 [1,7,10,0,6,0,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86806 : Forces 14 118 13 [1,7,10,0,6,0,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48706 : Forces 14 118 12 [1,7,10,0,6,0,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86803⟩, True.intro⟩, step86804⟩, True.intro⟩, step86805⟩, True.intro⟩, step86806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26348 : Forces 14 118 11 [1,7,10,0,6,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48702⟩, True.intro⟩, step48703⟩, True.intro⟩, step48704⟩, True.intro⟩, step48705⟩, step48706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26349 : Forces 14 118 11 [1,7,0,10,6,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0x6db35492e520e4c9314398834518828c2),(348,p 0x6db35492e520e4c8314398834518828c2),(349,p 0x6db35492a4a0e4c831439882c518828c2),(233,p 0x36a94a49325071e318a24318818c2),(116,p 0x356b12840631818c6)] ?_
  decide +kernel

theorem step26350 : Forces 14 118 11 [1,7,0,0,6,10,9,0,4,0,0,2,3] [] Required := by
  refine priced 10004 [(690,p 0x6db35492a520e250612828f34518828c2),(230,p 0x6db35492a4a0e250610828f2c418820c2),(229,p 0x1b54a52499083891c318818c2),(230,p 0x6d529491284091c318818c2),(115,p 0x36529421081218c6)] ?_
  decide +kernel

theorem step26351 : Forces 14 118 11 [1,7,0,0,6,0,9,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(370,p 0x6db35491aa40a51c992628f34518828c2),(371,p 0x6db354914a40a51c992628f2c518828c2),(740,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step26352 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step48707 : Forces 14 118 12 [1,7,0,0,6,0,9,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132850 : Forces 14 118 14 [1,7,11,0,6,0,9,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132851 : Forces 14 118 14 [1,7,11,13,6,0,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step132852 : Forces 14 118 14 [1,7,11,0,6,13,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step132853 : Forces 14 118 14 [1,7,11,0,6,0,9,13,4,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0xd9aa48c520528e4c931478c41852082902),(715,p 0xa94a48f18c5162106)] ?_
  decide +kernel

theorem step132854 : Forces 14 118 14 [1,7,11,0,6,0,9,0,4,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step86807 : Forces 14 118 13 [1,7,11,0,6,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132851⟩, True.intro⟩, step132852⟩, True.intro⟩, step132853⟩, True.intro⟩, step132854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48708 : Forces 14 118 12 [1,7,11,0,6,0,9,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86807
  decide +kernel

theorem step48709 : Forces 14 118 12 [1,7,0,11,6,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 10003 [(263,p 0x1b35492e520e4c831439882c518828c2),(790,p 0x1b35492a4a0e4c731439882c518828c2),(526,p 0x12840631818c6),(789,p 0x8420318c)] ?_
  decide +kernel

theorem step48710 : Forces 14 118 12 [1,7,0,0,6,11,9,0,4,0,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492e520e250612828f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step48711 : Forces 14 118 12 [1,7,0,0,6,0,9,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48712 : Forces 14 118 12 [1,7,0,0,6,0,9,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26353 : Forces 14 118 11 [1,7,0,0,6,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48708⟩, step48709⟩, True.intro⟩, step48710⟩, True.intro⟩, step48711⟩, True.intro⟩, step48712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13651 : Forces 14 118 10 [1,7,0,0,6,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26348⟩, step26349⟩, True.intro⟩, step26350⟩, True.intro⟩, step26351⟩, True.intro⟩, step26352⟩, step26353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13652 : Forces 14 118 10 [1,7,0,0,6,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9235482a992628f34618830c2),(334,p 0xdb66a9235482a992628f34518828c2),(666,p 0x6d529492678c628b24318818c2)] ?_
  decide +kernel

theorem step13653 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,9,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13654 : Forces 14 118 10 [1,7,0,0,6,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 9997 [(392,p 0x6cd524caa992628f34518828c2),(392,p 0x6cd524aa6990628f2c518828c2),(196,p 0x6cd524aa698e628d2c518828c2),(785,p 0x113c631818c6)] ?_
  decide +kernel

theorem step6464 : Forces 14 118 9 [1,7,0,0,6,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13648⟩, step13649⟩, True.intro⟩, step13650⟩, step13651⟩, step13652⟩, True.intro⟩, step13653⟩, step13654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2877 : Forces 14 118 8 [1,7,0,0,6,0,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6464
  decide +kernel

theorem step2878 : Forces 14 118 8 [1,0,7,0,6,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524baa992628f1883162882),(454,p 0x1b6cd524aaa990628d1883162882),(455,p 0x1b294a2679a318a10840e1882),(454,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step2879 : Forces 14 118 8 [1,0,0,7,6,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6cd524daa992628831079a3082),(233,p 0x1b6cd524baa99062883106962882),(407,p 0x1b6cd524baa99062873106962882),(73,p 0x1b6cd524aa689062873106962882),(160,p 0x1b6cb524aa689062873105962882),(73,p 0x1b6cb524aa688e62873105962882),(102,p 0xd94a51344631848a1082),(58,p 0x6ad645118c60a1082),(102,p 0x6ad644f18c60a1082)] ?_
  decide +kernel

theorem step2880 : Forces 14 118 8 [1,0,0,0,6,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 204 [(7,p 0x1b6cd524daa51cc24e51e69a3082),(3,p 0x1b6cd524baa49cc24e51e69a3082),(3,p 0x1b6cd524aaa49cc24e51e6962882),(3,p 0x1b6cd524aa649cc24e51e6962882),(8,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step2881 : Forces 14 118 8 [1,0,0,0,6,0,7,0,4,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x1b6cd524a94839320c51e5962882),(385,p 0x1b64a524992838f1cc51648e1882),(384,p 0x1b54a524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step2882 : Forces 14 118 8 [1,0,0,0,6,0,0,7,4,0,0,2,3] [] Required := by
  refine priced 10002 [(188,p 0x1b6cd5246a9055324c52679a3082),(62,p 0x1b6cd5246a9055324c5226962882),(438,p 0x1b6cd5246a9055324c51e6962882),(62,p 0x1b6cd5245a9055324c51e6962882),(375,p 0x3652944cd18c51638e1882)] ?_
  decide +kernel

theorem step2883 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b55524c51e6962882),(578,p 0x1b356a1ab49755320c51e6962882),(144,p 0x1b356a1ab49755320c51a6962882),(116,p 0x1b356a1ab4954d11cc5164922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2884 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994d324c51e6962882),(790,p 0xd9aa4954d31cc51a5922082),(1579,p 0x44f18c61238a1082)] ?_
  decide +kernel

theorem step1434 : Forces 14 118 7 [1,0,0,0,6,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step2876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2877⟩, step2878⟩, step2879⟩, True.intro⟩, step2880⟩, step2881⟩, step2882⟩, True.intro⟩, step2883⟩, step2884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2885 : Forces 14 118 8 [1,0,0,0,0,6,0,0,4,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
