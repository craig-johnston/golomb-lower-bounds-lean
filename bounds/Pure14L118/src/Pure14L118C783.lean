import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37906 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71538 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71539 : Forces 14 118 12 [1,6,10,11,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step118277 : Forces 14 118 13 [1,6,10,0,4,11,8,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step118278 : Forces 14 118 13 [1,6,10,12,4,11,8,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118279 : Forces 14 118 13 [1,6,10,0,4,11,8,12,9,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354914a40a51c78c41852082902),(1333,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step152964 : Forces 14 118 14 [1,6,10,0,4,11,8,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152965 : Forces 14 118 14 [1,6,10,13,4,11,8,0,9,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step152966 : Forces 14 118 14 [1,6,10,0,4,11,8,13,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step152967 : Forces 14 118 14 [1,6,10,0,4,11,8,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118280 : Forces 14 118 13 [1,6,10,0,4,11,8,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step152964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152966⟩, True.intro⟩, True.intro⟩, step152967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118281 : Forces 14 118 13 [1,6,10,0,4,11,8,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71540 : Forces 14 118 12 [1,6,10,0,4,11,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118279⟩, True.intro⟩, step118280⟩, step118281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118282 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118283 : Forces 14 118 13 [1,6,10,12,4,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118284 : Forces 14 118 13 [1,6,10,0,4,12,8,11,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step152968 : Forces 14 118 14 [1,6,10,0,4,0,8,11,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152969 : Forces 14 118 14 [1,6,10,13,4,0,8,11,9,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step152970 : Forces 14 118 14 [1,6,10,0,4,13,8,11,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152971 : Forces 14 118 14 [1,6,10,0,4,0,8,11,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118285 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step152968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152969⟩, True.intro⟩, step152970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118286 : Forces 14 118 13 [1,6,10,0,4,0,8,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71541 : Forces 14 118 12 [1,6,10,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118283⟩, True.intro⟩, step118284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118285⟩, step118286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118287 : Forces 14 118 13 [1,6,10,0,4,0,8,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118288 : Forces 14 118 13 [1,6,10,12,4,0,8,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118289 : Forces 14 118 13 [1,6,10,0,4,12,8,0,9,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118290 : Forces 14 118 13 [1,6,10,0,4,0,8,12,9,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118291 : Forces 14 118 13 [1,6,10,0,4,0,8,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71542 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step118287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118288⟩, True.intro⟩, step118289⟩, True.intro⟩, step118290⟩, True.intro⟩, True.intro⟩, step118291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71543 : Forces 14 118 12 [1,6,10,0,4,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37907 : Forces 14 118 11 [1,6,10,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71539⟩, True.intro⟩, step71540⟩, True.intro⟩, step71541⟩, True.intro⟩, step71542⟩, step71543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71544 : Forces 14 118 12 [1,6,0,10,4,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71545 : Forces 14 118 12 [1,6,11,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step71546 : Forces 14 118 12 [1,6,0,10,4,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118292 : Forces 14 118 13 [1,6,0,10,4,0,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118293 : Forces 14 118 13 [1,6,12,10,4,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118294 : Forces 14 118 13 [1,6,0,10,4,12,8,11,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118295 : Forces 14 118 13 [1,6,0,10,4,0,8,11,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152972 : Forces 14 118 14 [1,6,0,10,4,0,8,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step152973 : Forces 14 118 14 [1,6,13,10,4,0,8,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step152974 : Forces 14 118 14 [1,6,0,10,4,13,8,11,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step152975 : Forces 14 118 14 [1,6,0,10,4,0,8,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step118296 : Forces 14 118 13 [1,6,0,10,4,0,8,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step152972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152973⟩, True.intro⟩, True.intro⟩, step152974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71547 : Forces 14 118 12 [1,6,0,10,4,0,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118293⟩, True.intro⟩, True.intro⟩, step118294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118295⟩, step118296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71548 : Forces 14 118 12 [1,6,0,10,4,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step71549 : Forces 14 118 12 [1,6,0,10,4,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37908 : Forces 14 118 11 [1,6,0,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71545⟩, True.intro⟩, True.intro⟩, step71546⟩, True.intro⟩, step71547⟩, True.intro⟩, step71548⟩, step71549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71550 : Forces 14 118 12 [1,6,0,0,4,10,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step71551 : Forces 14 118 12 [1,6,11,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step71552 : Forces 14 118 12 [1,6,0,11,4,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step71553 : Forces 14 118 12 [1,6,0,0,4,10,8,11,9,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step118297 : Forces 14 118 13 [1,6,0,0,4,10,8,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118298 : Forces 14 118 13 [1,6,12,0,4,10,8,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step118299 : Forces 14 118 13 [1,6,0,12,4,10,8,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118300 : Forces 14 118 13 [1,6,0,0,4,10,8,12,9,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118301 : Forces 14 118 13 [1,6,0,0,4,10,8,0,9,11,12,3,2] [] Required := by
  refine priced 13 [(1,p 0x2e520e250610828f34518828c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step71554 : Forces 14 118 12 [1,6,0,0,4,10,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step118297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118298⟩, step118299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118300⟩, True.intro⟩, True.intro⟩, step118301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71555 : Forces 14 118 12 [1,6,0,0,4,10,8,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37909 : Forces 14 118 11 [1,6,0,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71551⟩, step71552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71553⟩, True.intro⟩, step71554⟩, step71555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71556 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71557 : Forces 14 118 12 [1,6,11,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step118302 : Forces 14 118 13 [1,6,0,11,4,0,8,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118303 : Forces 14 118 13 [1,6,12,11,4,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118304 : Forces 14 118 13 [1,6,0,11,4,12,8,10,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118305 : Forces 14 118 13 [1,6,0,11,4,0,8,10,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118306 : Forces 14 118 13 [1,6,0,11,4,0,8,10,9,0,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step71558 : Forces 14 118 12 [1,6,0,11,4,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118303⟩, True.intro⟩, True.intro⟩, step118304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118305⟩, step118306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71559 : Forces 14 118 12 [1,6,0,0,4,11,8,10,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step118307 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118308 : Forces 14 118 13 [1,6,12,0,4,0,8,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118309 : Forces 14 118 13 [1,6,0,12,4,0,8,10,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118310 : Forces 14 118 13 [1,6,0,0,4,12,8,10,9,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118311 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,11,12,3,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step71560 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step118307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118308⟩, step118309⟩, True.intro⟩, step118310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118312 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118313 : Forces 14 118 13 [1,6,12,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118314 : Forces 14 118 13 [1,6,0,12,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118315 : Forces 14 118 13 [1,6,0,0,4,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118316 : Forces 14 118 13 [1,6,0,0,4,0,8,10,9,12,11,3,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step71561 : Forces 14 118 12 [1,6,0,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step118312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118313⟩, step118314⟩, True.intro⟩, step118315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37910 : Forces 14 118 11 [1,6,0,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71557⟩, step71558⟩, True.intro⟩, step71559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71560⟩, step71561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71562 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step118317 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118318 : Forces 14 118 13 [1,6,11,12,4,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step152976 : Forces 14 118 14 [1,6,11,0,4,12,8,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152977 : Forces 14 118 14 [1,6,11,13,4,12,8,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step169825 : Forces 14 118 15 [1,6,11,0,4,12,8,13,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169826 : Forces 14 118 15 [1,6,11,14,4,12,8,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169827 : Forces 14 118 15 [1,6,11,0,4,12,8,13,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step152978 : Forces 14 118 14 [1,6,11,0,4,12,8,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step169825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152979 : Forces 14 118 14 [1,6,11,0,4,12,8,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118319 : Forces 14 118 13 [1,6,11,0,4,12,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152978⟩, True.intro⟩, True.intro⟩, step152979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152980 : Forces 14 118 14 [1,6,11,0,4,0,8,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152981 : Forces 14 118 14 [1,6,11,13,4,0,8,12,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step152982 : Forces 14 118 14 [1,6,11,0,4,13,8,12,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152983 : Forces 14 118 14 [1,6,11,0,4,0,8,12,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118320 : Forces 14 118 13 [1,6,11,0,4,0,8,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152981⟩, True.intro⟩, step152982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118321 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71563 : Forces 14 118 12 [1,6,11,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step118317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118318⟩, True.intro⟩, step118319⟩, True.intro⟩, step118320⟩, True.intro⟩, True.intro⟩, step118321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71564 : Forces 14 118 12 [1,6,0,11,4,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step71565 : Forces 14 118 12 [1,6,0,0,4,11,8,0,9,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71566 : Forces 14 118 12 [1,6,0,0,4,0,8,11,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step71567 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,10,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37911 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step71562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71563⟩, step71564⟩, True.intro⟩, step71565⟩, True.intro⟩, step71566⟩, True.intro⟩, True.intro⟩, step71567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71568 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step118322 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step118323 : Forces 14 118 13 [1,6,11,12,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step118324 : Forces 14 118 13 [1,6,11,0,4,12,8,0,9,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a5084202908),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step169828 : Forces 14 118 15 [1,6,11,0,4,0,8,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step169829 : Forces 14 118 15 [1,6,11,14,4,0,8,12,9,0,10,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step169830 : Forces 14 118 15 [1,6,11,0,4,14,8,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step169831 : Forces 14 118 15 [1,6,11,0,4,0,8,12,9,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152984 : Forces 14 118 14 [1,6,11,0,4,0,8,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169829⟩, True.intro⟩, step169830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118325 : Forces 14 118 13 [1,6,11,0,4,0,8,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152984
  decide +kernel

theorem step118326 : Forces 14 118 13 [1,6,11,0,4,0,8,0,9,12,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step71569 : Forces 14 118 12 [1,6,11,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step118322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118323⟩, True.intro⟩, step118324⟩, True.intro⟩, step118325⟩, True.intro⟩, step118326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71570 : Forces 14 118 12 [1,6,0,11,4,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step71571 : Forces 14 118 12 [1,6,0,0,4,11,8,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step118327 : Forces 14 118 13 [1,6,0,0,4,0,8,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118328 : Forces 14 118 13 [1,6,12,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step169832 : Forces 14 118 15 [1,6,0,12,4,0,8,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169833 : Forces 14 118 15 [1,6,14,12,4,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step169834 : Forces 14 118 15 [1,6,0,12,4,14,8,11,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step169835 : Forces 14 118 15 [1,6,0,12,4,0,8,11,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152985 : Forces 14 118 14 [1,6,0,12,4,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169833⟩, True.intro⟩, True.intro⟩, step169834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118329 : Forces 14 118 13 [1,6,0,12,4,0,8,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152985
  decide +kernel

theorem step118330 : Forces 14 118 13 [1,6,0,0,4,12,8,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118331 : Forces 14 118 13 [1,6,0,0,4,0,8,11,9,12,10,3,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step71572 : Forces 14 118 12 [1,6,0,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step118327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118328⟩, step118329⟩, True.intro⟩, step118330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71573 : Forces 14 118 12 [1,6,0,0,4,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37912 : Forces 14 118 11 [1,6,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step71568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71569⟩, step71570⟩, True.intro⟩, step71571⟩, True.intro⟩, step71572⟩, True.intro⟩, step71573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20408 : Forces 14 118 10 [1,6,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37907⟩, step37908⟩, True.intro⟩, step37909⟩, True.intro⟩, step37910⟩, True.intro⟩, step37911⟩, step37912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37913 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71574 : Forces 14 118 12 [1,6,10,0,4,0,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71575 : Forces 14 118 12 [1,6,10,11,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step118332 : Forces 14 118 13 [1,6,10,0,4,11,8,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118333 : Forces 14 118 13 [1,6,10,12,4,11,8,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step152986 : Forces 14 118 14 [1,6,10,0,4,11,8,12,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152987 : Forces 14 118 14 [1,6,10,13,4,11,8,12,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step169836 : Forces 14 118 15 [1,6,10,0,4,11,8,12,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169837 : Forces 14 118 15 [1,6,10,14,4,11,8,12,13,9,0,3,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step169838 : Forces 14 118 15 [1,6,10,0,4,11,8,12,13,9,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step152988 : Forces 14 118 14 [1,6,10,0,4,11,8,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step169836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152989 : Forces 14 118 14 [1,6,10,0,4,11,8,12,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118334 : Forces 14 118 13 [1,6,10,0,4,11,8,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152988⟩, True.intro⟩, step152989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152990 : Forces 14 118 14 [1,6,10,0,4,11,8,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152991 : Forces 14 118 14 [1,6,10,13,4,11,8,0,12,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step152992 : Forces 14 118 14 [1,6,10,0,4,11,8,13,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step152993 : Forces 14 118 14 [1,6,10,0,4,11,8,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118335 : Forces 14 118 13 [1,6,10,0,4,11,8,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step152990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152992⟩, True.intro⟩, True.intro⟩, step152993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118336 : Forces 14 118 13 [1,6,10,0,4,11,8,0,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71576 : Forces 14 118 12 [1,6,10,0,4,11,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118334⟩, step118335⟩, True.intro⟩, step118336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118337 : Forces 14 118 13 [1,6,10,0,4,0,8,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118338 : Forces 14 118 13 [1,6,10,12,4,0,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118339 : Forces 14 118 13 [1,6,10,0,4,12,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step152994 : Forces 14 118 14 [1,6,10,0,4,0,8,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152995 : Forces 14 118 14 [1,6,10,13,4,0,8,11,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step152996 : Forces 14 118 14 [1,6,10,0,4,13,8,11,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152997 : Forces 14 118 14 [1,6,10,0,4,0,8,11,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118340 : Forces 14 118 13 [1,6,10,0,4,0,8,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step152994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152995⟩, True.intro⟩, step152996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118341 : Forces 14 118 13 [1,6,10,0,4,0,8,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71577 : Forces 14 118 12 [1,6,10,0,4,0,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118338⟩, True.intro⟩, step118339⟩, True.intro⟩, True.intro⟩, step118340⟩, True.intro⟩, step118341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118342 : Forces 14 118 13 [1,6,10,0,4,0,8,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118343 : Forces 14 118 13 [1,6,10,12,4,0,8,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118344 : Forces 14 118 13 [1,6,10,0,4,12,8,0,11,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118345 : Forces 14 118 13 [1,6,10,0,4,0,8,12,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118346 : Forces 14 118 13 [1,6,10,0,4,0,8,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71578 : Forces 14 118 12 [1,6,10,0,4,0,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118343⟩, True.intro⟩, step118344⟩, True.intro⟩, step118345⟩, True.intro⟩, True.intro⟩, step118346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71579 : Forces 14 118 12 [1,6,10,0,4,0,8,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37914 : Forces 14 118 11 [1,6,10,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71575⟩, True.intro⟩, step71576⟩, True.intro⟩, step71577⟩, step71578⟩, True.intro⟩, step71579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37915 : Forces 14 118 11 [1,6,0,10,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step71580 : Forces 14 118 12 [1,6,0,0,4,10,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step71581 : Forces 14 118 12 [1,6,11,0,4,10,8,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step71582 : Forces 14 118 12 [1,6,0,11,4,10,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step118347 : Forces 14 118 13 [1,6,0,0,4,10,8,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118348 : Forces 14 118 13 [1,6,12,0,4,10,8,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118349 : Forces 14 118 13 [1,6,0,12,4,10,8,11,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step152998 : Forces 14 118 14 [1,6,0,0,4,10,8,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step152999 : Forces 14 118 14 [1,6,13,0,4,10,8,11,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step153000 : Forces 14 118 14 [1,6,0,13,4,10,8,11,12,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step153001 : Forces 14 118 14 [1,6,0,0,4,10,8,11,12,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118350 : Forces 14 118 13 [1,6,0,0,4,10,8,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step152998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152999⟩, step153000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118351 : Forces 14 118 13 [1,6,0,0,4,10,8,11,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step71583 : Forces 14 118 12 [1,6,0,0,4,10,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118348⟩, step118349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118350⟩, True.intro⟩, step118351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118352 : Forces 14 118 13 [1,6,0,0,4,10,8,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118353 : Forces 14 118 13 [1,6,12,0,4,10,8,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step118354 : Forces 14 118 13 [1,6,0,12,4,10,8,0,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118355 : Forces 14 118 13 [1,6,0,0,4,10,8,12,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118356 : Forces 14 118 13 [1,6,0,0,4,10,8,0,11,9,12,3,2] [] Required := by
  refine priced 13 [(1,p 0x2e520e250610828f34518828c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step71584 : Forces 14 118 12 [1,6,0,0,4,10,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118353⟩, step118354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118355⟩, True.intro⟩, True.intro⟩, step118356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71585 : Forces 14 118 12 [1,6,0,0,4,10,8,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37916 : Forces 14 118 11 [1,6,0,0,4,10,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71581⟩, step71582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71583⟩, step71584⟩, True.intro⟩, step71585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71586 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71587 : Forces 14 118 12 [1,6,11,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71588 : Forces 14 118 12 [1,6,0,11,4,0,8,10,0,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step118357 : Forces 14 118 13 [1,6,0,0,4,11,8,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118358 : Forces 14 118 13 [1,6,12,0,4,11,8,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118359 : Forces 14 118 13 [1,6,0,12,4,11,8,10,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step153002 : Forces 14 118 14 [1,6,0,0,4,11,8,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step153003 : Forces 14 118 14 [1,6,13,0,4,11,8,10,12,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step153004 : Forces 14 118 14 [1,6,0,13,4,11,8,10,12,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step153005 : Forces 14 118 14 [1,6,0,0,4,11,8,10,12,9,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step118360 : Forces 14 118 13 [1,6,0,0,4,11,8,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153003⟩, step153004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118361 : Forces 14 118 13 [1,6,0,0,4,11,8,10,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71589 : Forces 14 118 12 [1,6,0,0,4,11,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118358⟩, step118359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118360⟩, True.intro⟩, step118361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118362 : Forces 14 118 13 [1,6,0,0,4,0,8,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118363 : Forces 14 118 13 [1,6,12,0,4,0,8,10,11,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118364 : Forces 14 118 13 [1,6,0,12,4,0,8,10,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118365 : Forces 14 118 13 [1,6,0,0,4,12,8,10,11,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118366 : Forces 14 118 13 [1,6,0,0,4,0,8,10,11,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step71590 : Forces 14 118 12 [1,6,0,0,4,0,8,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118363⟩, step118364⟩, True.intro⟩, step118365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71591 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,9,11,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step37917 : Forces 14 118 11 [1,6,0,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71587⟩, step71588⟩, True.intro⟩, step71589⟩, True.intro⟩, True.intro⟩, step71590⟩, True.intro⟩, step71591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71592 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step118367 : Forces 14 118 13 [1,6,11,0,4,0,8,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118368 : Forces 14 118 13 [1,6,11,12,4,0,8,0,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step153006 : Forces 14 118 14 [1,6,11,0,4,12,8,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153007 : Forces 14 118 14 [1,6,11,13,4,12,8,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step169839 : Forces 14 118 15 [1,6,11,0,4,12,8,13,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169840 : Forces 14 118 15 [1,6,11,14,4,12,8,13,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step169841 : Forces 14 118 15 [1,6,11,0,4,12,8,13,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153008 : Forces 14 118 14 [1,6,11,0,4,12,8,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step169839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153009 : Forces 14 118 14 [1,6,11,0,4,12,8,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118369 : Forces 14 118 13 [1,6,11,0,4,12,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153008⟩, True.intro⟩, True.intro⟩, step153009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153010 : Forces 14 118 14 [1,6,11,0,4,0,8,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153011 : Forces 14 118 14 [1,6,11,13,4,0,8,12,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step153012 : Forces 14 118 14 [1,6,11,0,4,13,8,12,10,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step153013 : Forces 14 118 14 [1,6,11,0,4,0,8,12,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118370 : Forces 14 118 13 [1,6,11,0,4,0,8,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153011⟩, True.intro⟩, step153012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118371 : Forces 14 118 13 [1,6,11,0,4,0,8,0,10,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71593 : Forces 14 118 12 [1,6,11,0,4,0,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step118367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118368⟩, True.intro⟩, step118369⟩, True.intro⟩, step118370⟩, True.intro⟩, True.intro⟩, step118371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71594 : Forces 14 118 12 [1,6,0,11,4,0,8,0,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step71595 : Forces 14 118 12 [1,6,0,0,4,11,8,0,10,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71596 : Forces 14 118 12 [1,6,0,0,4,0,8,11,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step71597 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,9,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37918 : Forces 14 118 11 [1,6,0,0,4,0,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step71592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71593⟩, step71594⟩, True.intro⟩, step71595⟩, True.intro⟩, step71596⟩, True.intro⟩, True.intro⟩, step71597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37919 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,9,10,3,2] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step20409 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37914⟩, step37915⟩, True.intro⟩, step37916⟩, True.intro⟩, step37917⟩, step37918⟩, True.intro⟩, step37919⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
