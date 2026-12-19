import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5348 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step5349 : Forces 13 101 7 [1,6,5,0,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51965528e62268c41862083102),(2,p 0x3262d45514473986922106)] ?_
  decide +kernel

theorem step5350 : Forces 13 101 7 [1,0,5,6,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 10003 [(289,p 0xc98b51965528e62239481ca3122082),(335,p 0xc98b5195d320e61e314818a3122082),(18,p 0xc98b5194d320e61e314818a3122082),(298,p 0xc98b5194d120e61e314818a3122082),(19,p 0x64c5a8ca6890730f18a4122082),(19,p 0x64c5a8ca6890730d18a4122082),(316,p 0x64c5a8aa6890730d18a4122082),(373,p 0x64c5a8aa6890730d14a4122082)] ?_
  decide +kernel

theorem step5351 : Forces 13 101 7 [1,0,5,0,6,2,0,0,0,4,0,3] [] Required := by
  refine priced 80 [(1,p 0xc98b51965528e612728f1c831a3082),(1,p 0xc98b51965528e612728d18831a3082),(2,p 0xc98b51965320e610728d1883122082),(4,p 0xc98b51955120e610728d1883122082),(6,p 0x3262d45513c739839ca10840e1882)] ?_
  decide +kernel

theorem step5352 : Forces 13 101 7 [1,0,5,0,0,2,6,0,0,4,0,3] [] Required := by
  refine priced 9999 [(221,p 0xc98b51964c41c620c4d120831e3882),(44,p 0xc98b51964a41c520c4cf1c831e3882),(635,p 0xc98b5194c941c420c3cd1083122082),(177,p 0xc98b5174c841c420c3c910830e1882),(191,p 0xc98b51544841c420c3c910830e1882),(192,p 0xc98b51544841c420c34910830e1882),(192,p 0x19316a2a421034910830e1882)] ?_
  decide +kernel

theorem step5353 : Forces 13 101 7 [1,0,5,0,0,2,0,6,0,4,0,3] [] Required := by
  refine priced 9999 [(189,p 0xc98b51931282a51cc44f18831a3082),(94,p 0xc98b51931282649cc44d18831a3082),(566,p 0xc98b5192d282241cc44d1883122082),(943,p 0xc98b51525282241cc34910830e1882)] ?_
  decide +kernel

theorem step5354 : Forces 13 101 7 [1,0,5,0,0,2,0,0,6,4,0,3] [] Required := by
  refine priced 9999 [(325,p 0xc98b50c5a4caa51cc4cf1c831a3082),(208,p 0xc98b50c5a4aaa49cc44d1883122082),(443,p 0xc98b50c5a4aa641cc3cd1083122082),(40,p 0xc98b50c5a4a9e39cc3c910830e1882),(79,p 0xc98b50c5a4a9e39cc34910830e1882),(443,p 0xc98b50c5a499e39cc34910830e1882),(40,p 0x192d6a1e39cc18a50e1882)] ?_
  decide +kernel

theorem step5355 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,4,6,3] [] Required := by
  refine priced 10001 [(294,p 0x32ca649cc44d1883122082),(588,p 0x32aa241cc3cd1883122082),(393,p 0x2e9a241cc3cd10830e1882),(588,p 0x2a9a241cc34910830e1882),(196,p 0x9a278e730d10840e1882)] ?_
  decide +kernel

theorem step1999 : Forces 13 101 6 [1,0,5,0,0,2,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step5348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5349⟩, True.intro⟩, step5350⟩, step5351⟩, True.intro⟩, step5352⟩, step5353⟩, step5354⟩, True.intro⟩, step5355⟩, True.intro⟩
  decide +kernel

theorem step5356 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step5357 : Forces 13 101 7 [1,6,0,5,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 4999 [(96,p 0xc98b51965528e622414834518828c2),(481,p 0xc98b51955120e61e394824418820c2),(192,p 0xc98b51755120e61e314824418820c2),(385,p 0xb5ac4210)] ?_
  decide +kernel

theorem step5358 : Forces 13 101 7 [1,0,6,5,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 10003 [(289,p 0xc98b51965528e62239481ca3122082),(335,p 0xc98b5195d320e61e314818a3122082),(18,p 0xc98b5194d320e61e314818a3122082),(298,p 0xc98b5194d120e61e314818a3122082),(19,p 0x64c5a8ca6890730f18a4122082),(19,p 0x64c5a8ca6890730d18a4122082),(316,p 0x64c5a8aa6890730d18a4122082),(373,p 0x64c5a8aa6890730d14a4122082)] ?_
  decide +kernel

theorem step5359 : Forces 13 101 7 [1,0,0,5,6,2,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(364,p 0xc98b51965324e610728839079a3082),(181,p 0xc98b51965324e61072873905962882),(364,p 0xc98b51955320e61072873905962882),(182,p 0xc98b5174511ce60e728739048a1082),(364,p 0x3262d45d11ce70a1082),(181,p 0x3262d45511ce70a1082)] ?_
  decide +kernel

theorem step5360 : Forces 13 101 7 [1,0,0,5,0,2,6,0,0,4,0,3] [] Required := by
  refine priced 10001 [(164,p 0xc98b51964c41c5a0c44829079a3082),(656,p 0xc98b51954941c420c3c72904922082),(328,p 0xc98b5194c941c420c3c72904922082),(327,p 0xc98b5154c841c420c3c62904922082),(246,p 0xc96b51121070a1082)] ?_
  decide +kernel

theorem step12229 : Forces 13 101 8 [1,0,0,5,0,2,0,6,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12230 : Forces 13 101 8 [1,7,0,5,0,2,0,6,0,4,0,3] [] Required := by
  refine priced 10001 [(292,p 0x64c5a8c98941528e62241483c618830c2),(293,p 0x64c5a8c98941528e622414834418820c2),(117,p 0x64c5a8b94941120e61e314824418820c2),(409,p 0x64c5a8b94941120e61a314824418820c2),(117,p 0x64c5a8a92941120e61a314824418820c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step12231 : Forces 13 101 8 [1,0,7,5,0,2,0,6,0,4,0,3] [] Required := by
  refine priced 9998 [(135,p 0x64c5a8c98941930e626414820a31a3082),(608,p 0x64c5a8c94941320e61e314818a3122082),(169,p 0x64c5a8b94941120e61a314818a3122082),(608,p 0x3262d45c94a0890730d18a4122082),(169,p 0x19316a12949120e60a1082)] ?_
  decide +kernel

theorem step12232 : Forces 13 101 8 [1,0,0,5,7,2,0,6,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12233 : Forces 13 101 8 [1,0,0,5,0,2,7,6,0,4,0,3] [] Required := by
  refine priced 10004 [(328,p 0x64c5a8c98940c49c624c44829089e3882),(410,p 0x64c5a8c96940a49c524c4482906922082),(246,p 0xc98b5094a44922082),(737,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12234 : Forces 13 101 8 [1,0,0,5,0,2,0,6,7,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step26792 : Forces 13 101 9 [1,0,0,5,0,2,0,6,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step265565 : Forces 13 101 13 [1,8,0,5,0,2,0,6,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265566 : Forces 13 101 13 [1,8,12,5,0,2,0,6,0,4,7,3] [] Required := by
  refine priced 10000 [(476,p 0xc98941320e61a3148),(1905,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step265567 : Forces 13 101 13 [1,8,0,5,12,2,0,6,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265568 : Forces 13 101 13 [1,8,0,5,0,2,12,6,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265569 : Forces 13 101 13 [1,8,0,5,0,2,0,6,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177680 : Forces 13 101 12 [1,8,0,5,0,2,0,6,0,4,7,3] [] Required := by
  refine splitGap ?_ step265565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265566⟩, True.intro⟩, step265567⟩, True.intro⟩, step265568⟩, True.intro⟩, step265569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110628 : Forces 13 101 11 [1,8,0,5,0,2,0,6,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step177680
  decide +kernel

theorem step58329 : Forces 13 101 10 [1,8,0,5,0,2,0,6,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step110628
  decide +kernel

theorem step26793 : Forces 13 101 9 [1,8,0,5,0,2,0,6,0,4,7,3] [] Required := by
  refine advance 0 2 ?_ step58329
  decide +kernel

theorem step26794 : Forces 13 101 9 [1,0,8,5,0,2,0,6,0,4,7,3] [] Required := by
  refine priced 10002 [(119,p 0xc98941930e622414818a31a3082),(238,p 0xc98941528e622414818a31a3082),(119,p 0xc98941528e622414818a3122082),(953,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step26795 : Forces 13 101 9 [1,0,0,5,8,2,0,6,0,4,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26796 : Forces 13 101 9 [1,0,0,5,0,2,8,6,0,4,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step26797 : Forces 13 101 9 [1,0,0,5,0,2,0,6,8,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step12235 : Forces 13 101 8 [1,0,0,5,0,2,0,6,0,4,7,3] [] Required := by
  refine splitGap ?_ step26792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26793⟩, step26794⟩, True.intro⟩, step26795⟩, True.intro⟩, step26796⟩, True.intro⟩, step26797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5361 : Forces 13 101 7 [1,0,0,5,0,2,0,6,0,4,0,3] [] Required := by
  refine splitGap ?_ step12229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12230⟩, step12231⟩, True.intro⟩, step12232⟩, True.intro⟩, step12233⟩, True.intro⟩, step12234⟩, True.intro⟩, step12235⟩, True.intro⟩
  decide +kernel

theorem step5362 : Forces 13 101 7 [1,0,0,5,0,2,0,0,6,4,0,3] [] Required := by
  refine priced 5001 [(204,p 0xc98b50c5a4caa49cc3c72906962882),(31,p 0xc98b50c5a4caa49cc3c72905922082),(204,p 0xc98b50c5a4ba641cc3c72905922082),(94,p 0xc98b50c5a4aa641cc3c62904922082),(94,p 0xc98b50c5a49a641cc3c62904922082),(94,p 0xc98b50c5a499e39cc34629048a1082)] ?_
  decide +kernel

theorem step12236 : Forces 13 101 8 [1,0,0,5,0,2,0,0,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step12237 : Forces 13 101 8 [1,7,0,5,0,2,0,0,0,4,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step12238 : Forces 13 101 8 [1,0,7,5,0,2,0,0,0,4,6,3] [] Required := by
  refine priced 10003 [(556,p 0x1955320e61e394818a3122082),(555,p 0xca6990730f18a4122082),(556,p 0xca6890730f18a4122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step12239 : Forces 13 101 8 [1,0,0,5,7,2,0,0,0,4,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12240 : Forces 13 101 8 [1,0,0,5,0,2,7,0,0,4,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step26798 : Forces 13 101 9 [1,0,0,5,0,2,0,7,0,4,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step26799 : Forces 13 101 9 [1,8,0,5,0,2,0,7,0,4,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26800 : Forces 13 101 9 [1,0,8,5,0,2,0,7,0,4,6,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step26801 : Forces 13 101 9 [1,0,0,5,8,2,0,7,0,4,6,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step26802 : Forces 13 101 9 [1,0,0,5,0,2,8,7,0,4,6,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step26803 : Forces 13 101 9 [1,0,0,5,0,2,0,7,8,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12241 : Forces 13 101 8 [1,0,0,5,0,2,0,7,0,4,6,3] [] Required := by
  refine splitGap ?_ step26798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26799⟩, step26800⟩, True.intro⟩, step26801⟩, True.intro⟩, step26802⟩, True.intro⟩, step26803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12242 : Forces 13 101 8 [1,0,0,5,0,2,0,0,7,4,6,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step5363 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,4,6,3] [] Required := by
  refine splitGap ?_ step12236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12237⟩, step12238⟩, True.intro⟩, step12239⟩, True.intro⟩, step12240⟩, step12241⟩, step12242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2000 : Forces 13 101 6 [1,0,0,5,0,2,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step5356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5357⟩, step5358⟩, True.intro⟩, step5359⟩, True.intro⟩, step5360⟩, step5361⟩, step5362⟩, True.intro⟩, step5363⟩, True.intro⟩
  decide +kernel

theorem step2001 : Forces 13 101 6 [1,0,0,0,5,2,0,0,0,4,0,3] [] Required := by
  refine priced 10005 [(227,p 0x19316a32caa51cc24e51e69a3082),(228,p 0x19316a32caa49cc20e51e69a3082),(454,p 0x19316a32aa241cc1ce51a48e1882),(455,p 0x19316a2a9a241cc1ce51a48e1882),(227,p 0xc98b51544f1ce61638e1882),(227,p 0xc96b50842038a1082),(227,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2002 : Forces 13 101 6 [1,0,0,0,0,2,5,0,0,4,0,3] [] Required := by
  refine priced 10000 [(57,p 0x19316a32c98838c418aa289e3882),(113,p 0x19316a32c94838a41889e4922082),(341,p 0x19316a32a92838841889e4922082),(682,p 0x19316a32992838841879a4922082),(568,p 0x19316a2a890838841879648e1882),(114,p 0xa1082)] ?_
  decide +kernel

end Pure13L101
