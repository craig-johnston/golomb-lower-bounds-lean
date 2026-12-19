import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36349 : Forces 14 118 11 [1,4,0,0,9,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68909 : Forces 14 118 12 [1,4,10,0,9,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68910 : Forces 14 118 12 [1,4,10,11,9,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step115285 : Forces 14 118 13 [1,4,10,0,9,11,7,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115286 : Forces 14 118 13 [1,4,10,12,9,11,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step115287 : Forces 14 118 13 [1,4,10,0,9,11,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115288 : Forces 14 118 13 [1,4,10,0,9,11,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115289 : Forces 14 118 13 [1,4,10,0,9,11,7,0,3,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step68911 : Forces 14 118 12 [1,4,10,0,9,11,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115287⟩, True.intro⟩, step115288⟩, step115289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68912 : Forces 14 118 12 [1,4,10,0,9,0,7,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68913 : Forces 14 118 12 [1,4,10,0,9,0,7,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step115290 : Forces 14 118 13 [1,4,10,0,9,0,7,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115291 : Forces 14 118 13 [1,4,10,12,9,0,7,0,3,0,11,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c83143988),(455,p 0xa94a49325071e398a)] ?_
  decide +kernel

theorem step115292 : Forces 14 118 13 [1,4,10,0,9,12,7,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step115293 : Forces 14 118 13 [1,4,10,0,9,0,7,12,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115294 : Forces 14 118 13 [1,4,10,0,9,0,7,0,3,12,11,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step68914 : Forces 14 118 12 [1,4,10,0,9,0,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115291⟩, True.intro⟩, step115292⟩, True.intro⟩, step115293⟩, True.intro⟩, step115294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36350 : Forces 14 118 11 [1,4,10,0,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68910⟩, True.intro⟩, step68911⟩, True.intro⟩, step68912⟩, True.intro⟩, step68913⟩, step68914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68915 : Forces 14 118 12 [1,4,0,10,9,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68916 : Forces 14 118 12 [1,4,11,10,9,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step68917 : Forces 14 118 12 [1,4,0,10,9,11,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step68918 : Forces 14 118 12 [1,4,0,10,9,0,7,11,3,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x36d9aa48b520528e4c9314398834518828c2),(222,p 0x36d9aa48a520528e4c831439882c518828c2),(222,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step68919 : Forces 14 118 12 [1,4,0,10,9,0,7,0,3,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step68920 : Forces 14 118 12 [1,4,0,10,9,0,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step36351 : Forces 14 118 11 [1,4,0,10,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68916⟩, True.intro⟩, True.intro⟩, step68917⟩, True.intro⟩, step68918⟩, True.intro⟩, step68919⟩, step68920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68921 : Forces 14 118 12 [1,4,0,0,9,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step115295 : Forces 14 118 13 [1,4,11,0,9,10,7,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115296 : Forces 14 118 13 [1,4,11,12,9,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a9483894184a0a),(454,p 0x1b6cd524a948389418420a),(455,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step115297 : Forces 14 118 13 [1,4,11,0,9,10,7,12,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step115298 : Forces 14 118 13 [1,4,11,0,9,10,7,0,3,12,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step151388 : Forces 14 118 14 [1,4,11,0,9,10,7,0,3,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step151389 : Forces 14 118 14 [1,4,11,13,9,10,7,0,3,0,12,6,2] [] Required := by
  refine priced 9998 [(588,p 0x366a9254941c4a0c),(588,p 0x152949264a0e),(1765,p 0x54a5244a10)] ?_
  decide +kernel

theorem step151390 : Forces 14 118 14 [1,4,11,0,9,10,7,13,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step151391 : Forces 14 118 14 [1,4,11,0,9,10,7,0,3,13,12,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step115299 : Forces 14 118 13 [1,4,11,0,9,10,7,0,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step151388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151390⟩, True.intro⟩, step151391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68922 : Forces 14 118 12 [1,4,11,0,9,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115297⟩, True.intro⟩, step115298⟩, step115299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68923 : Forces 14 118 12 [1,4,0,11,9,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step68924 : Forces 14 118 12 [1,4,0,0,9,10,7,11,3,0,0,6,2] [] Required := by
  refine priced 9998 [(771,p 0xdb66a922d4814a38f34518828c2),(143,p 0x6d9314914a40d24418820c2),(57,p 0x36a94a48b24418820c2),(39,p 0x36a94a4891c318818c2),(323,p 0xd94a5091c318818c2),(10,p 0xd5ac2108)] ?_
  decide +kernel

theorem step68925 : Forces 14 118 12 [1,4,0,0,9,10,7,0,3,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step68926 : Forces 14 118 12 [1,4,0,0,9,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36352 : Forces 14 118 11 [1,4,0,0,9,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68922⟩, step68923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68924⟩, True.intro⟩, step68925⟩, step68926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36353 : Forces 14 118 11 [1,4,0,0,9,0,7,10,3,0,0,6,2] [] Required := by
  refine priced 9998 [(658,p 0x6db354916a40a51c992628f34518828c2),(131,p 0x6db354916a40a51c990628d2c518828c2),(132,p 0x1b54a52478c628b24318818c2),(395,p 0x1b54a52478c628b1c318818c2),(131,p 0x6d529490c630b1c318818c2),(132,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step36354 : Forces 14 118 11 [1,4,0,0,9,0,7,0,3,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step68927 : Forces 14 118 12 [1,4,0,0,9,0,7,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68928 : Forces 14 118 12 [1,4,11,0,9,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step115300 : Forces 14 118 13 [1,4,0,11,9,0,7,0,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115301 : Forces 14 118 13 [1,4,12,11,9,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step151392 : Forces 14 118 14 [1,4,0,11,9,12,7,0,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151393 : Forces 14 118 14 [1,4,13,11,9,12,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151394 : Forces 14 118 14 [1,4,0,11,9,12,7,13,3,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step151395 : Forces 14 118 14 [1,4,0,11,9,12,7,0,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115302 : Forces 14 118 13 [1,4,0,11,9,12,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151394⟩, True.intro⟩, step151395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115303 : Forces 14 118 13 [1,4,0,11,9,0,7,12,3,0,10,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48b520528e4c931439882c518828c2),(1,p 0x1529491e318a24318818c2)] ?_
  decide +kernel

theorem step115304 : Forces 14 118 13 [1,4,0,11,9,0,7,0,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68929 : Forces 14 118 12 [1,4,0,11,9,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115301⟩, True.intro⟩, True.intro⟩, step115302⟩, True.intro⟩, step115303⟩, True.intro⟩, step115304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68930 : Forces 14 118 12 [1,4,0,0,9,11,7,0,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step68931 : Forces 14 118 12 [1,4,0,0,9,0,7,11,3,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step68932 : Forces 14 118 12 [1,4,0,0,9,0,7,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36355 : Forces 14 118 11 [1,4,0,0,9,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68928⟩, step68929⟩, True.intro⟩, step68930⟩, True.intro⟩, step68931⟩, True.intro⟩, step68932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19250 : Forces 14 118 10 [1,4,0,0,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36350⟩, step36351⟩, True.intro⟩, step36352⟩, True.intro⟩, step36353⟩, True.intro⟩, step36354⟩, step36355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36356 : Forces 14 118 11 [1,4,0,0,0,9,7,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68933 : Forces 14 118 12 [1,4,10,0,0,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step68934 : Forces 14 118 12 [1,4,10,11,0,9,7,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step115305 : Forces 14 118 13 [1,4,10,0,11,9,7,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115306 : Forces 14 118 13 [1,4,10,12,11,9,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step115307 : Forces 14 118 13 [1,4,10,0,11,9,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115308 : Forces 14 118 13 [1,4,10,0,11,9,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115309 : Forces 14 118 13 [1,4,10,0,11,9,7,0,3,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step68935 : Forces 14 118 12 [1,4,10,0,11,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115307⟩, True.intro⟩, step115308⟩, step115309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68936 : Forces 14 118 12 [1,4,10,0,0,9,7,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68937 : Forces 14 118 12 [1,4,10,0,0,9,7,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step115310 : Forces 14 118 13 [1,4,10,0,0,9,7,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step115311 : Forces 14 118 13 [1,4,10,12,0,9,7,0,3,0,11,6,2] [] Required := by
  refine priced 4 [(1,p 0xb96a49325071e2948)] ?_
  decide +kernel

theorem step151396 : Forces 14 118 14 [1,4,10,0,12,9,7,0,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step151397 : Forces 14 118 14 [1,4,10,13,12,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step151398 : Forces 14 118 14 [1,4,10,0,12,9,7,13,3,0,11,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step151399 : Forces 14 118 14 [1,4,10,0,12,9,7,0,3,13,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115312 : Forces 14 118 13 [1,4,10,0,12,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151398⟩, True.intro⟩, step151399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115313 : Forces 14 118 13 [1,4,10,0,0,9,7,12,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115314 : Forces 14 118 13 [1,4,10,0,0,9,7,0,3,12,11,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step68938 : Forces 14 118 12 [1,4,10,0,0,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115311⟩, step115312⟩, True.intro⟩, True.intro⟩, step115313⟩, True.intro⟩, step115314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36357 : Forces 14 118 11 [1,4,10,0,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68934⟩, step68935⟩, True.intro⟩, True.intro⟩, step68936⟩, True.intro⟩, step68937⟩, step68938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68939 : Forces 14 118 12 [1,4,0,10,0,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68940 : Forces 14 118 12 [1,4,11,10,0,9,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68941 : Forces 14 118 12 [1,4,0,10,11,9,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step68942 : Forces 14 118 12 [1,4,0,10,0,9,7,11,3,0,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6cd5245a9029472639482c518828c2),(953,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68943 : Forces 14 118 12 [1,4,0,10,0,9,7,0,3,11,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step115315 : Forces 14 118 13 [1,4,0,10,0,9,7,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115316 : Forces 14 118 13 [1,4,12,10,0,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151400 : Forces 14 118 14 [1,4,0,10,12,9,7,0,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151401 : Forces 14 118 14 [1,4,13,10,12,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step151402 : Forces 14 118 14 [1,4,0,10,12,9,7,13,3,0,11,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step151403 : Forces 14 118 14 [1,4,0,10,12,9,7,0,3,13,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115317 : Forces 14 118 13 [1,4,0,10,12,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151402⟩, True.intro⟩, step151403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115318 : Forces 14 118 13 [1,4,0,10,0,9,7,12,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115319 : Forces 14 118 13 [1,4,0,10,0,9,7,0,3,12,11,6,2] [] Required := by
  refine priced 9998 [(385,p 0x2a520e25061e39482c418820c2),(384,p 0x264a0e25061e39482c418820c2),(769,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step68944 : Forces 14 118 12 [1,4,0,10,0,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115316⟩, True.intro⟩, step115317⟩, True.intro⟩, True.intro⟩, step115318⟩, True.intro⟩, step115319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36358 : Forces 14 118 11 [1,4,0,10,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68940⟩, True.intro⟩, step68941⟩, True.intro⟩, True.intro⟩, step68942⟩, True.intro⟩, step68943⟩, step68944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68945 : Forces 14 118 12 [1,4,0,0,10,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step68946 : Forces 14 118 12 [1,4,11,0,10,9,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68947 : Forces 14 118 12 [1,4,0,11,10,9,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step68948 : Forces 14 118 12 [1,4,0,0,10,9,7,11,3,0,0,6,2] [] Required := by
  refine priced 9998 [(771,p 0xdb66a922d4814a38f34518828c2),(143,p 0x6d9314914a40d24418820c2),(57,p 0x36a94a48b24418820c2),(39,p 0x36a94a4891c318818c2),(323,p 0xd94a5091c318818c2),(10,p 0xd5ac2108)] ?_
  decide +kernel

theorem step68949 : Forces 14 118 12 [1,4,0,0,10,9,7,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e290612828f34518828c2),(545,p 0x366ad435692a520e250610828f2c518828c2),(364,p 0x1b356a1ab495290712830d2c418820c2)] ?_
  decide +kernel

theorem step68950 : Forces 14 118 12 [1,4,0,0,10,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step36359 : Forces 14 118 11 [1,4,0,0,10,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68946⟩, step68947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68948⟩, True.intro⟩, step68949⟩, step68950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36360 : Forces 14 118 11 [1,4,0,0,0,9,7,10,3,0,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36361 : Forces 14 118 11 [1,4,0,0,0,9,7,0,3,10,0,6,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36362 : Forces 14 118 11 [1,4,0,0,0,9,7,0,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step19251 : Forces 14 118 10 [1,4,0,0,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36357⟩, step36358⟩, step36359⟩, True.intro⟩, True.intro⟩, step36360⟩, True.intro⟩, step36361⟩, step36362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19252 : Forces 14 118 10 [1,4,0,0,0,0,7,9,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step19253 : Forces 14 118 10 [1,4,0,0,0,0,7,0,3,9,0,6,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step36363 : Forces 14 118 11 [1,4,0,0,0,0,7,0,3,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36364 : Forces 14 118 11 [1,4,10,0,0,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step68951 : Forces 14 118 12 [1,4,0,10,0,0,7,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68952 : Forces 14 118 12 [1,4,11,10,0,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115320 : Forces 14 118 13 [1,4,0,10,11,0,7,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115321 : Forces 14 118 13 [1,4,12,10,11,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151404 : Forces 14 118 14 [1,4,0,10,11,12,7,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151405 : Forces 14 118 14 [1,4,13,10,11,12,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151406 : Forces 14 118 14 [1,4,0,10,11,12,7,13,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step151407 : Forces 14 118 14 [1,4,0,10,11,12,7,0,3,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step115322 : Forces 14 118 13 [1,4,0,10,11,12,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151406⟩, True.intro⟩, step151407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115323 : Forces 14 118 13 [1,4,0,10,11,0,7,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115324 : Forces 14 118 13 [1,4,0,10,11,0,7,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68953 : Forces 14 118 12 [1,4,0,10,11,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115321⟩, True.intro⟩, True.intro⟩, step115322⟩, True.intro⟩, step115323⟩, True.intro⟩, step115324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115325 : Forces 14 118 13 [1,4,0,10,0,11,7,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115326 : Forces 14 118 13 [1,4,12,10,0,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151408 : Forces 14 118 14 [1,4,0,10,12,11,7,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151409 : Forces 14 118 14 [1,4,13,10,12,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151410 : Forces 14 118 14 [1,4,0,10,12,11,7,13,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step151411 : Forces 14 118 14 [1,4,0,10,12,11,7,0,3,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step115327 : Forces 14 118 13 [1,4,0,10,12,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151410⟩, True.intro⟩, step151411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115328 : Forces 14 118 13 [1,4,0,10,0,11,7,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115329 : Forces 14 118 13 [1,4,0,10,0,11,7,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68954 : Forces 14 118 12 [1,4,0,10,0,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115326⟩, True.intro⟩, step115327⟩, True.intro⟩, True.intro⟩, step115328⟩, True.intro⟩, step115329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115330 : Forces 14 118 13 [1,4,0,10,0,0,7,11,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115331 : Forces 14 118 13 [1,4,12,10,0,0,7,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step115332 : Forces 14 118 13 [1,4,0,10,12,0,7,11,3,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48b520528e4c931439882c518828c2),(1,p 0x1529491e318a24318818c2)] ?_
  decide +kernel

theorem step151412 : Forces 14 118 14 [1,4,0,10,0,12,7,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151413 : Forces 14 118 14 [1,4,13,10,0,12,7,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151414 : Forces 14 118 14 [1,4,0,10,13,12,7,11,3,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48b520528e2c518828c2),(1333,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step151415 : Forces 14 118 14 [1,4,0,10,0,12,7,11,3,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step115333 : Forces 14 118 13 [1,4,0,10,0,12,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151413⟩, True.intro⟩, step151414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115334 : Forces 14 118 13 [1,4,0,10,0,0,7,11,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68955 : Forces 14 118 12 [1,4,0,10,0,0,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115331⟩, True.intro⟩, step115332⟩, step115333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68956 : Forces 14 118 12 [1,4,0,10,0,0,7,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36365 : Forces 14 118 11 [1,4,0,10,0,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68952⟩, True.intro⟩, step68953⟩, step68954⟩, True.intro⟩, step68955⟩, True.intro⟩, step68956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68957 : Forces 14 118 12 [1,4,0,0,10,0,7,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68958 : Forces 14 118 12 [1,4,11,0,10,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115335 : Forces 14 118 13 [1,4,0,11,10,0,7,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115336 : Forces 14 118 13 [1,4,12,11,10,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151416 : Forces 14 118 14 [1,4,0,11,10,12,7,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151417 : Forces 14 118 14 [1,4,13,11,10,12,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step168869 : Forces 14 118 15 [1,4,0,11,10,12,7,13,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step168870 : Forces 14 118 15 [1,4,14,11,10,12,7,13,3,0,9,6,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step168871 : Forces 14 118 15 [1,4,0,11,10,12,7,13,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151418 : Forces 14 118 14 [1,4,0,11,10,12,7,13,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151419 : Forces 14 118 14 [1,4,0,11,10,12,7,0,3,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step115337 : Forces 14 118 13 [1,4,0,11,10,12,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151418⟩, True.intro⟩, step151419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115338 : Forces 14 118 13 [1,4,0,11,10,0,7,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115339 : Forces 14 118 13 [1,4,0,11,10,0,7,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68959 : Forces 14 118 12 [1,4,0,11,10,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115336⟩, True.intro⟩, True.intro⟩, step115337⟩, True.intro⟩, step115338⟩, True.intro⟩, step115339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115340 : Forces 14 118 13 [1,4,0,0,10,11,7,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115341 : Forces 14 118 13 [1,4,12,0,10,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151420 : Forces 14 118 14 [1,4,0,12,10,11,7,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151421 : Forces 14 118 14 [1,4,13,12,10,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151422 : Forces 14 118 14 [1,4,0,12,10,11,7,13,3,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48b520528e2c518828c2),(1333,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step151423 : Forces 14 118 14 [1,4,0,12,10,11,7,0,3,13,9,6,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step115342 : Forces 14 118 13 [1,4,0,12,10,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151422⟩, True.intro⟩, step151423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115343 : Forces 14 118 13 [1,4,0,0,10,11,7,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115344 : Forces 14 118 13 [1,4,0,0,10,11,7,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68960 : Forces 14 118 12 [1,4,0,0,10,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115341⟩, step115342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115343⟩, True.intro⟩, step115344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68961 : Forces 14 118 12 [1,4,0,0,10,0,7,11,3,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b354916a40a51c992628f2c518828c2),(1,p 0x54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step68962 : Forces 14 118 12 [1,4,0,0,10,0,7,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36366 : Forces 14 118 11 [1,4,0,0,10,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68958⟩, step68959⟩, True.intro⟩, step68960⟩, True.intro⟩, step68961⟩, True.intro⟩, step68962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36367 : Forces 14 118 11 [1,4,0,0,0,10,7,0,3,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step36368 : Forces 14 118 11 [1,4,0,0,0,0,7,10,3,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step36369 : Forces 14 118 11 [1,4,0,0,0,0,7,0,3,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step19254 : Forces 14 118 10 [1,4,0,0,0,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step36363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36364⟩, step36365⟩, step36366⟩, step36367⟩, True.intro⟩, step36368⟩, True.intro⟩, step36369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
