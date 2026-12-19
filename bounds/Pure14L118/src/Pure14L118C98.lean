import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6278 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24938 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46280 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46281 : Forces 14 118 12 [1,8,10,11,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step46282 : Forces 14 118 12 [1,8,10,0,4,11,7,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step46283 : Forces 14 118 12 [1,8,10,0,4,0,7,6,11,0,0,2,3] [] Required := by
  refine priced 25 [(2,p 0x36d9aa48c520528e4c931478c41852082902),(1,p 0xd94a50f18c5162106)] ?_
  decide +kernel

theorem step46284 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,11,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x366ad464a4a0524e4c831468a41852082902),(357,p 0x366ad454a4a04a4e44831458a41842082102),(358,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step46285 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24939 : Forces 14 118 11 [1,8,10,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46281⟩, True.intro⟩, step46282⟩, True.intro⟩, True.intro⟩, step46283⟩, step46284⟩, step46285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24940 : Forces 14 118 11 [1,8,0,10,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 9997 [(357,p 0x6db6cc4a0524e4c9314418834518828c2),(714,p 0x6db64a4a04a4e44831439882c518828c2),(358,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step24941 : Forces 14 118 11 [1,8,0,0,4,10,7,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24942 : Forces 14 118 11 [1,8,0,0,4,0,7,6,10,0,0,2,3] [] Required := by
  refine priced 10001 [(755,p 0x6db354918a40a51c992628f34518828c2),(94,p 0x36d94a48a520890628d2c518828c2),(94,p 0x6ca52878c628b24318818c2),(189,p 0x6ca52878c628b1c318818c2),(94,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24943 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,10,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x6cd5a8d94940a49c990628f2c518828c2),(227,p 0x6cd5a8c94940a49c890628d2c518828c2),(227,p 0x6cd5a8a94940a49c890628d2c418820c2),(455,p 0x6cd5a8a94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step46286 : Forces 14 118 12 [1,8,0,0,4,0,7,6,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46287 : Forces 14 118 12 [1,8,11,0,4,0,7,6,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d525281293911cc5162906),(1428,p 0xaa64a503463142908),(1429,p 0x5494a42108)] ?_
  decide +kernel

theorem step46288 : Forces 14 118 12 [1,8,0,11,4,0,7,6,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step46289 : Forces 14 118 12 [1,8,0,0,4,11,7,6,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46290 : Forces 14 118 12 [1,8,0,0,4,0,7,6,11,0,10,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354916a40a51c992628f2c518828c2),(454,p 0x1b354914a40a51c990628f2c518828c2),(455,p 0xa52878c628b1c318818c2),(454,p 0x18c6)] ?_
  decide +kernel

theorem step46291 : Forces 14 118 12 [1,8,0,0,4,0,7,6,0,11,10,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24944 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46287⟩, step46288⟩, True.intro⟩, step46289⟩, True.intro⟩, True.intro⟩, step46290⟩, step46291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13232 : Forces 14 118 10 [1,8,0,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24939⟩, step24940⟩, True.intro⟩, step24941⟩, True.intro⟩, True.intro⟩, step24942⟩, step24943⟩, step24944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6279 : Forces 14 118 9 [1,8,0,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13232
  decide +kernel

theorem step6280 : Forces 14 118 9 [1,0,8,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(238,p 0xdb6d98940a49c992628f1883162882),(238,p 0xdb6d96940a49c992628f1883162882),(714,p 0xdb6a94940949c890628b1483122082),(239,p 0x1b55325281a318a14840e1882)] ?_
  decide +kernel

theorem step6281 : Forces 14 118 9 [1,0,0,8,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0xdb6d96940a49c99062873106962882),(139,p 0xdb6a92940949c89062873105962882),(139,p 0x36aa64a503c631438e1882)] ?_
  decide +kernel

theorem step6282 : Forces 14 118 9 [1,0,0,0,4,8,7,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6283 : Forces 14 118 9 [1,0,0,0,4,0,7,6,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a39320c51e6962882),(217,p 0xd94a50f18c51238e1882)] ?_
  decide +kernel

theorem step6284 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,8,0,2,3] [] Required := by
  refine priced 10001 [(208,p 0xd9ab51b35281a939528c52279a3082),(296,p 0xd9ab51b2d2814939120c51a5962882),(564,p 0xd9ab515292812939120c51a5922082),(89,p 0x6cd5a8a9294111cc51648e1882),(327,p 0x38a1082)] ?_
  decide +kernel

theorem step6285 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,0,8,2,3] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step2670 : Forces 14 118 8 [1,0,0,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6279⟩, step6280⟩, step6281⟩, True.intro⟩, step6282⟩, True.intro⟩, True.intro⟩, step6283⟩, step6284⟩, step6285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2671 : Forces 14 118 8 [1,0,0,0,4,0,0,6,7,0,0,2,3] [] Required := by
  refine priced 10002 [(188,p 0x1b6cd5246a9055324c52679a3082),(62,p 0x1b6cd5246a9055324c5226962882),(438,p 0x1b6cd5246a9055324c51e6962882),(62,p 0x1b6cd5245a9055324c51e6962882),(375,p 0x3652944cd18c51638e1882)] ?_
  decide +kernel

theorem step2672 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36625055320c51e6962882),(294,p 0x1b356a2a52504d120c51a5922082),(294,p 0x1b356a2a52504d120c51a58e1882),(589,p 0x38a1082)] ?_
  decide +kernel

theorem step2673 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,0,7,2,3] [] Required := by
  refine priced 10003 [(258,p 0xdb66a5055324c51e6962882),(361,p 0xdb65a504d120c51a5962882),(309,p 0xdaa4a504d120c51a58e1882),(103,p 0xda64a5044f18c51638e1882),(618,p 0xaa64a5044d18c51638e1882),(464,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step2674 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755320c51e6962882),(2,p 0x36d94a4954d11cc51a4922082),(2,p 0xd94a51344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13233 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step24945 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step24946 : Forces 14 118 11 [1,7,9,10,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step24947 : Forces 14 118 11 [1,7,9,0,4,10,0,0,6,0,0,2,3] [] Required := by
  refine priced 9998 [(385,p 0x6db354932a92730939478c41862083102),(384,p 0x6db35492aa92730939478c41852082902),(769,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step46292 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46293 : Forces 14 118 12 [1,7,9,11,4,0,10,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46294 : Forces 14 118 12 [1,7,9,0,4,11,10,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step46295 : Forces 14 118 12 [1,7,9,0,4,0,10,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step46296 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step46297 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24948 : Forces 14 118 11 [1,7,9,0,4,0,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step46292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46293⟩, True.intro⟩, step46294⟩, True.intro⟩, step46295⟩, True.intro⟩, step46296⟩, step46297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24949 : Forces 14 118 11 [1,7,9,0,4,0,0,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step24950 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step24951 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,0,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a9255344831468a41852082902),(2,p 0x52944cf3463142108)] ?_
  decide +kernel

theorem step13234 : Forces 14 118 10 [1,7,9,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step24945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24946⟩, True.intro⟩, step24947⟩, step24948⟩, step24949⟩, True.intro⟩, step24950⟩, step24951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13235 : Forces 14 118 10 [1,7,0,9,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step13236 : Forces 14 118 10 [1,7,0,0,4,9,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0xdb66a9265524e612728f34618830c2),(333,p 0xdb252924d11ce60e728b1c318818c2),(333,p 0xdaa52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step24952 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46298 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step46299 : Forces 14 118 12 [1,7,10,11,4,0,9,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step46300 : Forces 14 118 12 [1,7,10,0,4,11,9,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step46301 : Forces 14 118 12 [1,7,10,0,4,0,9,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46302 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step84865 : Forces 14 118 13 [1,7,10,0,4,0,9,0,6,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step84866 : Forces 14 118 13 [1,7,10,12,4,0,9,0,6,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step84867 : Forces 14 118 13 [1,7,10,0,4,12,9,0,6,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step84868 : Forces 14 118 13 [1,7,10,0,4,0,9,12,6,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step84869 : Forces 14 118 13 [1,7,10,0,4,0,9,0,6,12,11,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step46303 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step84865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84866⟩, True.intro⟩, step84867⟩, True.intro⟩, step84868⟩, True.intro⟩, step84869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24953 : Forces 14 118 11 [1,7,10,0,4,0,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step46298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46299⟩, True.intro⟩, step46300⟩, True.intro⟩, step46301⟩, True.intro⟩, step46302⟩, step46303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24954 : Forces 14 118 11 [1,7,0,10,4,0,9,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6db35492e520e4c8314418834518828c2),(169,p 0x6db35492e520e4c8314398834518828c2),(339,p 0x6db35492a4a0e4c8314398834518828c2),(170,p 0x6db31492a4a0e44731439882c518828c2),(508,p 0xb5ac4210)] ?_
  decide +kernel

theorem step24955 : Forces 14 118 11 [1,7,0,0,4,10,9,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db35492a520e250612828f34518828c2),(257,p 0x1b6ca524990838b1c318818c2),(512,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step24956 : Forces 14 118 11 [1,7,0,0,4,0,9,10,6,0,0,2,3] [] Required := by
  refine priced 10001 [(755,p 0x6db354918a40a51c992628f34518828c2),(94,p 0x36d94a48a520890628d2c518828c2),(94,p 0x6ca52878c628b24318818c2),(189,p 0x6ca52878c628b1c318818c2),(94,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step24957 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,10,0,2,3] [] Required := by
  refine priced 10000 [(465,p 0x6cd5a86ad25ca41c992628f34518828c2),(233,p 0x6cd5a86ad254a41c990628f2c518828c2),(232,p 0x6cd5a86ad254a41c990628d2c518828c2),(233,p 0x3662d44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step46304 : Forces 14 118 12 [1,7,0,0,4,0,9,0,6,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step131988 : Forces 14 118 14 [1,7,11,0,4,0,9,0,6,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step131989 : Forces 14 118 14 [1,7,11,13,4,0,9,0,6,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c73143188),(1539,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step131990 : Forces 14 118 14 [1,7,11,0,4,13,9,0,6,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0xd9aa495250712830841478a41852082902),(357,p 0x3252924c841c2908),(1072,p 0x2a52924c841c2908)] ?_
  decide +kernel

theorem step131991 : Forces 14 118 14 [1,7,11,0,4,0,9,13,6,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step131992 : Forces 14 118 14 [1,7,11,0,4,0,9,0,6,13,10,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step84870 : Forces 14 118 13 [1,7,11,0,4,0,9,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step131988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131989⟩, True.intro⟩, step131990⟩, True.intro⟩, step131991⟩, True.intro⟩, step131992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46305 : Forces 14 118 12 [1,7,11,0,4,0,9,0,6,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step84870
  decide +kernel

theorem step46306 : Forces 14 118 12 [1,7,0,11,4,0,9,0,6,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step46307 : Forces 14 118 12 [1,7,0,0,4,11,9,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46308 : Forces 14 118 12 [1,7,0,0,4,0,9,11,6,0,10,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354916a40a51c992628f2c518828c2),(454,p 0x1b354914a40a51c990628f2c518828c2),(455,p 0xa52878c628b1c318818c2),(454,p 0x18c6)] ?_
  decide +kernel

theorem step46309 : Forces 14 118 12 [1,7,0,0,4,0,9,0,6,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24958 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step46304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46305⟩, step46306⟩, True.intro⟩, step46307⟩, True.intro⟩, step46308⟩, True.intro⟩, step46309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13237 : Forces 14 118 10 [1,7,0,0,4,0,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step24952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24953⟩, step24954⟩, True.intro⟩, step24955⟩, True.intro⟩, step24956⟩, True.intro⟩, step24957⟩, step24958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13238 : Forces 14 118 10 [1,7,0,0,4,0,0,9,6,0,0,2,3] [] Required := by
  refine priced 9997 [(208,p 0xdb66a9235482a992628f34518828c2),(625,p 0xdb66a922d482a992628f34518828c2),(417,p 0x1b294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13239 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,9,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13240 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,0,9,2,3] [] Required := by
  refine priced 9997 [(392,p 0x6cd524caa992628f34518828c2),(392,p 0x6cd524aa6990628f2c518828c2),(196,p 0x6cd524aa6890628d2c518828c2),(785,p 0x113c631818c6)] ?_
  decide +kernel

theorem step6286 : Forces 14 118 9 [1,7,0,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step13233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13234⟩, step13235⟩, True.intro⟩, step13236⟩, step13237⟩, step13238⟩, True.intro⟩, step13239⟩, step13240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2675 : Forces 14 118 8 [1,7,0,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6286
  decide +kernel

theorem step2676 : Forces 14 118 8 [1,0,7,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524baa992628f1883162882),(454,p 0x1b6cd524aaa990628d1883162882),(455,p 0x1b294a2679a318a10840e1882),(454,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step2677 : Forces 14 118 8 [1,0,0,7,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6cd524daa992628831079a3082),(233,p 0x1b6cd524baa99062883106962882),(407,p 0x1b6cd524baa99062873106962882),(73,p 0x1b6cd524aa689062873106962882),(160,p 0x1b6cb524aa689062873105962882),(73,p 0x1b6cb524aa688e62873105962882),(102,p 0xd94a51344631848a1082),(58,p 0x6ad645118c60a1082),(102,p 0x6ad644f18c60a1082)] ?_
  decide +kernel

theorem step2678 : Forces 14 118 8 [1,0,0,0,4,7,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(135,p 0x1b6cd524daa51cc24e51e79a3082),(68,p 0x1b6cd524daa51cc24e51e69a3082),(135,p 0x1b6cd524baa49cc24e51e69a3082),(203,p 0x1b6cd524ba649cc24e51e69a3082),(270,p 0x1b6cd524ba649cc24e51e6922082),(135,p 0x1b5ca5249a239cc1ce51238e1882),(135,p 0x1b5ca52499e39cc1ce51238e1882),(135,p 0x3652944cf1ce61238e1882),(676,p 0xa1082)] ?_
  decide +kernel

theorem step2679 : Forces 14 118 8 [1,0,0,0,4,0,7,0,6,0,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x1b6cd524a94839324c51e6962882),(294,p 0x1b6cd524a94839320c51a5962882),(294,p 0x1b64a524992838f1cc51648e1882),(295,p 0x18b58842038a1082)] ?_
  decide +kernel

theorem step2680 : Forces 14 118 8 [1,0,0,0,4,0,0,7,6,0,0,2,3] [] Required := by
  refine priced 10002 [(188,p 0x1b6cd5246a9055324c52679a3082),(62,p 0x1b6cd5246a9055324c5226962882),(438,p 0x1b6cd5246a9055324c51e6962882),(62,p 0x1b6cd5245a9055324c51e6962882),(375,p 0x3652944cd18c51638e1882)] ?_
  decide +kernel

theorem step2681 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b55524c51e6962882),(578,p 0x1b356a1ab49755320c51e6962882),(144,p 0x1b356a1ab49755320c51a6962882),(116,p 0x1b356a1ab4954d11cc5164922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2682 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa4994d324c51e6962882),(790,p 0xd9aa4954d31cc51a5922082),(1579,p 0x44f18c61238a1082)] ?_
  decide +kernel

theorem step1397 : Forces 14 118 7 [1,0,0,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step2674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2675⟩, step2676⟩, step2677⟩, True.intro⟩, step2678⟩, step2679⟩, step2680⟩, True.intro⟩, step2681⟩, step2682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2683 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,6,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
