import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88330 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step88331 : Forces 17 181 15 [1,3,14,0,12,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step88332 : Forces 17 181 15 [1,3,0,14,12,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step109353 : Forces 17 181 16 [1,3,0,0,12,14,8,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step109354 : Forces 17 181 16 [1,3,15,0,12,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step109355 : Forces 17 181 16 [1,3,0,15,12,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137999 : Forces 17 181 17 [1,3,0,0,12,14,8,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138000 : Forces 17 181 17 [1,3,16,0,12,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step138001 : Forces 17 181 17 [1,3,0,16,12,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step161960 : Forces 17 181 18 [1,3,0,0,12,14,8,15,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step173805 : Forces 17 181 19 [1,3,17,0,12,14,8,15,16,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173806 : Forces 17 181 19 [1,3,17,18,12,14,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 39 ?_
  decide +kernel

theorem step173807 : Forces 17 181 19 [1,3,17,0,12,14,8,15,16,9,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step173808 : Forces 17 181 19 [1,3,17,0,12,14,8,15,16,9,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161961 : Forces 17 181 18 [1,3,17,0,12,14,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173807⟩, True.intro⟩, step173808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161962 : Forces 17 181 18 [1,3,0,17,12,14,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step161963 : Forces 17 181 18 [1,3,0,0,12,14,8,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step161964 : Forces 17 181 18 [1,3,0,0,12,14,8,15,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138002 : Forces 17 181 17 [1,3,0,0,12,14,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161961⟩, step161962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161963⟩, True.intro⟩, step161964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138003 : Forces 17 181 17 [1,3,0,0,12,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step138004 : Forces 17 181 17 [1,3,0,0,12,14,8,15,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109356 : Forces 17 181 16 [1,3,0,0,12,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138000⟩, step138001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138002⟩, True.intro⟩, step138003⟩, True.intro⟩, step138004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138005 : Forces 17 181 17 [1,3,0,0,12,14,8,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step161965 : Forces 17 181 18 [1,3,16,0,12,14,8,0,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step161966 : Forces 17 181 18 [1,3,16,17,12,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step173809 : Forces 17 181 19 [1,3,16,0,12,14,8,17,15,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173810 : Forces 17 181 19 [1,3,16,18,12,14,8,17,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 49 ?_
  decide +kernel

theorem step177959 : Forces 17 181 22 [1,3,16,0,12,14,8,17,15,9,18,10,0,6,5,2] [21] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177960 : Forces 17 181 22 [1,3,16,21,12,14,8,17,15,9,18,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 37 ?_
  decide +kernel

theorem step177961 : Forces 17 181 22 [1,3,16,0,12,14,8,17,15,9,18,10,21,6,5,2] [] Required := by
  refine collision 4 7 12 16 34 ?_
  decide +kernel

theorem step177894 : Forces 17 181 21 [1,3,16,0,12,14,8,17,15,9,18,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177166 : Forces 17 181 20 [1,3,16,0,12,14,8,17,15,9,18,10,0,6,5,2] [] Required := by
  refine advance 0 3 ?_ step177894
  decide +kernel

theorem step173811 : Forces 17 181 19 [1,3,16,0,12,14,8,17,15,9,18,10,0,6,5,2] [] Required := by
  refine advance 1 3 ?_ step177166
  decide +kernel

theorem step173812 : Forces 17 181 19 [1,3,16,0,12,14,8,17,15,9,0,10,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step161967 : Forces 17 181 18 [1,3,16,0,12,14,8,17,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173811⟩, True.intro⟩, step173812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161968 : Forces 17 181 18 [1,3,16,0,12,14,8,0,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step161969 : Forces 17 181 18 [1,3,16,0,12,14,8,0,15,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a18b4992d0714830941478c41862083102),(4,p 0x21356a18b4972d0714830841478c41862083102),(12,p 0x1d356a18b497290712830841478c41852082902),(8,p 0xc98b50b5a4a92838841858841842082102),(4,p 0x325ad444841c2108),(2,p 0x16b5884202108)] ?_
  decide +kernel

theorem step138006 : Forces 17 181 17 [1,3,16,0,12,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161967⟩, True.intro⟩, True.intro⟩, step161968⟩, True.intro⟩, step161969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138007 : Forces 17 181 17 [1,3,0,16,12,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step138008 : Forces 17 181 17 [1,3,0,0,12,14,8,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step138009 : Forces 17 181 17 [1,3,0,0,12,14,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step138010 : Forces 17 181 17 [1,3,0,0,12,14,8,0,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109357 : Forces 17 181 16 [1,3,0,0,12,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138006⟩, step138007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138008⟩, True.intro⟩, True.intro⟩, step138009⟩, True.intro⟩, step138010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109358 : Forces 17 181 16 [1,3,0,0,12,14,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step109359 : Forces 17 181 16 [1,3,0,0,12,14,8,0,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88333 : Forces 17 181 15 [1,3,0,0,12,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109354⟩, step109355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109356⟩, step109357⟩, True.intro⟩, step109358⟩, True.intro⟩, step109359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109360 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step109361 : Forces 17 181 16 [1,3,15,0,12,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step109362 : Forces 17 181 16 [1,3,0,15,12,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(370,p 0x2141ac3662d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step138011 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138012 : Forces 17 181 17 [1,3,16,0,12,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step138013 : Forces 17 181 17 [1,3,0,16,12,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step138014 : Forces 17 181 17 [1,3,0,0,12,15,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3a62d4316916b40f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step138015 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138016 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109363 : Forces 17 181 16 [1,3,0,0,12,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138012⟩, step138013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138014⟩, True.intro⟩, step138015⟩, True.intro⟩, step138016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109364 : Forces 17 181 16 [1,3,0,0,12,0,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step138017 : Forces 17 181 17 [1,3,0,0,12,0,8,14,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step138018 : Forces 17 181 17 [1,3,16,0,12,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac6b5464b4a0524e4c831478a41852082902),(715,p 0x35ad1294873182108),(2142,p 0x1294863182108)] ?_
  decide +kernel

theorem step138019 : Forces 17 181 17 [1,3,0,16,12,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(217,p 0x10a0d6106ac835464c4a0624e54931441883c718838c2),(653,p 0x8506b0735664b4a0524e44831439882c518828c2),(869,p 0x12948631818c6)] ?_
  decide +kernel

theorem step138020 : Forces 17 181 17 [1,3,0,0,12,16,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138021 : Forces 17 181 17 [1,3,0,0,12,0,8,14,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138022 : Forces 17 181 17 [1,3,0,0,12,0,8,14,0,9,15,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109365 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138018⟩, step138019⟩, True.intro⟩, step138020⟩, True.intro⟩, True.intro⟩, step138021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109366 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88334 : Forces 17 181 15 [1,3,0,0,12,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109361⟩, step109362⟩, True.intro⟩, step109363⟩, True.intro⟩, True.intro⟩, step109364⟩, True.intro⟩, step109365⟩, True.intro⟩, step109366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109367 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step109368 : Forces 17 181 16 [1,3,15,0,12,0,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step109369 : Forces 17 181 16 [1,3,0,15,12,0,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step109370 : Forces 17 181 16 [1,3,0,0,12,15,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109371 : Forces 17 181 16 [1,3,0,0,12,0,8,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step138023 : Forces 17 181 17 [1,3,0,0,12,0,8,0,14,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step138024 : Forces 17 181 17 [1,3,16,0,12,0,8,0,14,9,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835835ab2a520e44731468a41852082902),(2,p 0xd6b489083873182108)] ?_
  decide +kernel

theorem step138025 : Forces 17 181 17 [1,3,0,16,12,0,8,0,14,9,15,10,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x42835839ab2e520e4c831439882c518828c2),(527,p 0x42835835ab2e520e44731439882c518828c2),(526,p 0x10840631818c6)] ?_
  decide +kernel

theorem step138026 : Forces 17 181 17 [1,3,0,0,12,16,8,0,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138027 : Forces 17 181 17 [1,3,0,0,12,0,8,16,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138028 : Forces 17 181 17 [1,3,0,0,12,0,8,0,14,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109372 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138024⟩, step138025⟩, True.intro⟩, step138026⟩, True.intro⟩, step138027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109373 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step88335 : Forces 17 181 15 [1,3,0,0,12,0,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109368⟩, step109369⟩, True.intro⟩, step109370⟩, True.intro⟩, step109371⟩, True.intro⟩, True.intro⟩, step109372⟩, True.intro⟩, step109373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109374 : Forces 17 181 16 [1,3,0,0,12,0,8,0,0,9,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step109375 : Forces 17 181 16 [1,3,15,0,12,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step109376 : Forces 17 181 16 [1,3,0,15,12,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 10001 [(130,p 0x2141ac20d5906a8db2620e54a31441883c718838c2),(260,p 0x10a0d60e6accae520e4c831439882c518828c2),(519,p 0x10a0d60e6accaa520e44831439882c518828c2),(1039,p 0x990840631818c6)] ?_
  decide +kernel

theorem step109377 : Forces 17 181 16 [1,3,0,0,12,15,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109378 : Forces 17 181 16 [1,3,0,0,12,0,8,15,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step109379 : Forces 17 181 16 [1,3,0,0,12,0,8,0,15,9,14,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109380 : Forces 17 181 16 [1,3,0,0,12,0,8,0,0,9,14,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41ca92628f34618830c2),(4,p 0x195cb41ca90628f34618830c2),(12,p 0x195ca41c990628f34518828c2),(8,p 0x1754941c88e628b24418820c2),(4,p 0x1544841c78c62891c318818c2),(2,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step88336 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109375⟩, step109376⟩, True.intro⟩, step109377⟩, True.intro⟩, step109378⟩, step109379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88337 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71420 : Forces 17 181 14 [1,3,0,0,12,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88331⟩, step88332⟩, True.intro⟩, step88333⟩, True.intro⟩, step88334⟩, step88335⟩, True.intro⟩, step88336⟩, True.intro⟩, step88337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52733 : Forces 17 181 13 [1,3,0,0,12,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71420
  decide +kernel

end Pure17L181
