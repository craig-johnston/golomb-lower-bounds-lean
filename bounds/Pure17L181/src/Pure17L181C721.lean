import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47538 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47539 : Forces 17 181 13 [1,3,12,0,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83711 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83712 : Forces 17 181 15 [1,3,14,12,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step83713 : Forces 17 181 15 [1,3,0,12,14,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131455 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131456 : Forces 17 181 17 [1,3,16,12,0,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131457 : Forces 17 181 17 [1,3,0,12,16,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131458 : Forces 17 181 17 [1,3,0,12,0,14,9,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step157276 : Forces 17 181 18 [1,3,0,12,0,14,9,11,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157277 : Forces 17 181 18 [1,3,17,12,0,14,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step157278 : Forces 17 181 18 [1,3,0,12,17,14,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x42835841ab20d519312818938b498524a3c718838c2),(334,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2)] ?_
  decide +kernel

theorem step157279 : Forces 17 181 18 [1,3,0,12,0,14,9,11,17,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157280 : Forces 17 181 18 [1,3,0,12,0,14,9,11,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131459 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157277⟩, True.intro⟩, step157278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131460 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104320 : Forces 17 181 16 [1,3,0,12,0,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131456⟩, True.intro⟩, step131457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131458⟩, True.intro⟩, step131459⟩, True.intro⟩, step131460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83714 : Forces 17 181 15 [1,3,0,12,0,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104320
  decide +kernel

theorem step83715 : Forces 17 181 15 [1,3,0,12,0,0,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83716 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83717 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67864 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83712⟩, True.intro⟩, step83713⟩, step83714⟩, True.intro⟩, True.intro⟩, step83715⟩, True.intro⟩, step83716⟩, True.intro⟩, step83717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47540 : Forces 17 181 13 [1,3,0,12,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67864
  decide +kernel

theorem step83718 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step83719 : Forces 17 181 15 [1,3,14,0,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83720 : Forces 17 181 15 [1,3,0,14,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131461 : Forces 17 181 17 [1,3,0,0,12,14,9,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131462 : Forces 17 181 17 [1,3,16,0,12,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131463 : Forces 17 181 17 [1,3,0,16,12,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131464 : Forces 17 181 17 [1,3,0,0,12,14,9,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(326,p 0x42835884f5a862d2316816b39134618830c2),(109,p 0x42835874d5a862d2316816b39134618830c2),(435,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step131465 : Forces 17 181 17 [1,3,0,0,12,14,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step131466 : Forces 17 181 17 [1,3,0,0,12,14,9,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104321 : Forces 17 181 16 [1,3,0,0,12,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131462⟩, step131463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131464⟩, True.intro⟩, step131465⟩, True.intro⟩, step131466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83721 : Forces 17 181 15 [1,3,0,0,12,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104321
  decide +kernel

theorem step83722 : Forces 17 181 15 [1,3,0,0,12,0,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83723 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83724 : Forces 17 181 15 [1,3,0,0,12,0,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67865 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83719⟩, step83720⟩, True.intro⟩, step83721⟩, True.intro⟩, True.intro⟩, step83722⟩, True.intro⟩, step83723⟩, True.intro⟩, step83724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47541 : Forces 17 181 13 [1,3,0,0,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67865
  decide +kernel

theorem step83725 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83726 : Forces 17 181 15 [1,3,14,0,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131467 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131468 : Forces 17 181 17 [1,3,16,14,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131469 : Forces 17 181 17 [1,3,0,14,16,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131470 : Forces 17 181 17 [1,3,0,14,0,12,9,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131471 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131472 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104322 : Forces 17 181 16 [1,3,0,14,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131468⟩, True.intro⟩, step131469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131470⟩, True.intro⟩, step131471⟩, True.intro⟩, step131472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83727 : Forces 17 181 15 [1,3,0,14,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104322
  decide +kernel

theorem step131473 : Forces 17 181 17 [1,3,0,0,14,12,9,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131474 : Forces 17 181 17 [1,3,16,0,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131475 : Forces 17 181 17 [1,3,0,16,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131476 : Forces 17 181 17 [1,3,0,0,14,12,9,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(326,p 0x42835884f5a862d2316816b39134618830c2),(109,p 0x42835874d5a862d2316816b39134618830c2),(435,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step131477 : Forces 17 181 17 [1,3,0,0,14,12,9,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step131478 : Forces 17 181 17 [1,3,0,0,14,12,9,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step104323 : Forces 17 181 16 [1,3,0,0,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131474⟩, step131475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131476⟩, True.intro⟩, step131477⟩, True.intro⟩, step131478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83728 : Forces 17 181 15 [1,3,0,0,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104323
  decide +kernel

theorem step83729 : Forces 17 181 15 [1,3,0,0,0,12,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83730 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83731 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67866 : Forces 17 181 14 [1,3,0,0,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83726⟩, step83727⟩, step83728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83729⟩, True.intro⟩, step83730⟩, True.intro⟩, step83731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47542 : Forces 17 181 13 [1,3,0,0,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67866
  decide +kernel

theorem step47543 : Forces 17 181 13 [1,3,0,0,0,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step47544 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47545 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step25696 : Forces 17 181 12 [1,3,0,0,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47539⟩, step47540⟩, step47541⟩, step47542⟩, True.intro⟩, True.intro⟩, step47543⟩, True.intro⟩, step47544⟩, True.intro⟩, step47545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25697 : Forces 17 181 12 [1,3,0,0,0,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(226,p 0x8506b10a0b50e5a4c9883975513c718838c2),(225,p 0x8506b0d98b50c5a4b94839344f2c518828c2),(75,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(76,p 0x8506b0c98b50c5a4a9483913cd2c518828c2),(300,p 0x8506b0c98b50c5a4a9483913cd2c418820c2),(226,p 0x1ad6972d6a10840f2c91c318818c2),(150,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25698 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 9999 [(236,p 0x8506b0835641aa36c9883974d13c718838c2),(315,p 0x8506b0835641aa32c98839545134618830c2),(158,p 0x1d35ac2e990838f34b24418820c2),(157,p 0xd6b4a90840f2c91c318818c2),(315,p 0xd6b4990840d2c91c318818c2),(315,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step25699 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10412 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(213,p 0x85d356a32b96839344f34518828c2),(213,p 0x85d356a32b94839344f34518828c2),(212,p 0x85d356a2eb94839344f2c518828c2),(426,p 0x75b316a2ea9283913cd24418820c2),(213,p 0x6592d6a2a890838f34b1c318818c2),(212,p 0x6572d6a2a890838f3491c318818c2)] ?_
  decide +kernel

theorem step10413 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a3262505d54cf34618830c2),(4,p 0x21861356a325a505d544f34618830c2),(12,p 0x2185d356a325a5055344f34518828c2),(8,p 0x216d9316a2e52504d13cb24418820c2),(4,p 0x6d964b5a8525244f3491c318818c2),(2,p 0x1b64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10414 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step25700 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282eaa6394834618830c2),(4,p 0x10c309ab5192d282eaa2394834618830c2),(12,p 0x10c2e9ab5192d282a9a2394834518828c2),(8,p 0x10b6c98b51729282689e294824418820c2),(4,p 0xdb2c96b50a4a489e314a1c318818c2),(2,p 0x36c96b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25701 : Forces 17 181 12 [1,3,11,10,0,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step25702 : Forces 17 181 12 [1,3,0,10,11,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 82 [(2,p 0x86184e5a8c989417548314418834618830c2),(4,p 0x86174d5a8c9694154c8314398834518828c2),(1,p 0x85b64c5a8b96941544831439882c518828c2),(1,p 0x85b64c5a8b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step25703 : Forces 17 181 12 [1,3,0,10,0,11,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9996 [(317,p 0x86184e5a8c98941728e622414834618830c2),(159,p 0x86174d5a8c98941728e622414834618830c2),(476,p 0x85d64c5a8b94941320e61e314824418820c2),(159,p 0x85b64c5a8a94941120e61a314824418820c2),(79,p 0x75964c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step47546 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49caa6394834618830c2),(4,p 0x86184d5a8c96940b49caa2394834618830c2),(12,p 0x86174d5a8c96940a49c9a2394834518828c2),(8,p 0x85b64c5a8b94940949c89e294824418820c2),(4,p 0x36cb25ad429291e314a1c318818c2),(2,p 0xdb25ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step47547 : Forces 17 181 13 [1,3,12,10,0,0,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47548 : Forces 17 181 13 [1,3,0,10,12,0,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(107,p 0x430c282d464c4a05a4e54931441883c718838c2),(214,p 0x430ba6ad464b4a05a4e4c8314398834518828c2),(160,p 0x430b662d464b4a05a4e4c831439882c518828c2),(214,p 0x430b662d464b4a0524e4c831439882c518828c2),(321,p 0x42fb662d45ca4a0524e44831439882c518828c2),(214,p 0x325ad6)] ?_
  decide +kernel

theorem step47549 : Forces 17 181 13 [1,3,0,10,0,12,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9996 [(56,p 0x430c282d46cc4a0624e2d262a49483c718838c2),(226,p 0x430c282d464c4a05a4e29262641483c718838c2),(622,p 0x21759316a2e525025271e314824418820c2),(339,p 0x216d9316a2e525025271e314824418820c2),(226,p 0x325ad6),(395,p 0x6318)] ?_
  decide +kernel

theorem step47550 : Forces 17 181 13 [1,3,0,10,0,0,11,9,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(164,p 0x430ba6ad4316918b40b59caa2414834518828c2),(164,p 0x430ba6ad4316918b40b59caa239482c518828c2),(164,p 0x2185d356a18b48b5a0aa239482c518828c2),(164,p 0x21859316a18b48b5a09a239482c518828c2),(655,p 0x10b6c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step47551 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 10003 [(85,p 0x430a0c58f628c98940b49caa2414834618830c2),(428,p 0x430a0c58e628c98940b49caa2414834618830c2),(85,p 0x42e98c58c628b96940a49c89e31482c518828c2),(257,p 0x42d98c58c628b94940949c89e31482c418820c2),(171,p 0x42d98c58c628b94940949c89a294824418820c2),(85,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83732 : Forces 17 181 15 [1,3,0,10,0,0,11,9,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83733 : Forces 17 181 15 [1,3,14,10,0,0,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step83734 : Forces 17 181 15 [1,3,0,10,14,0,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131479 : Forces 17 181 17 [1,3,0,10,0,14,11,9,0,6,0,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131480 : Forces 17 181 17 [1,3,16,10,0,14,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131481 : Forces 17 181 17 [1,3,0,10,16,14,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131482 : Forces 17 181 17 [1,3,0,10,0,14,11,9,16,6,0,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step131483 : Forces 17 181 17 [1,3,0,10,0,14,11,9,0,6,16,12,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step131484 : Forces 17 181 17 [1,3,0,10,0,14,11,9,0,6,0,12,16,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step104324 : Forces 17 181 16 [1,3,0,10,0,14,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step131479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131480⟩, True.intro⟩, step131481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131482⟩, True.intro⟩, step131483⟩, True.intro⟩, step131484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83735 : Forces 17 181 15 [1,3,0,10,0,14,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104324
  decide +kernel

theorem step83736 : Forces 17 181 15 [1,3,0,10,0,0,11,9,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83737 : Forces 17 181 15 [1,3,0,10,0,0,11,9,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step83738 : Forces 17 181 15 [1,3,0,10,0,0,11,9,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67867 : Forces 17 181 14 [1,3,0,10,0,0,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step83732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83733⟩, True.intro⟩, step83734⟩, step83735⟩, True.intro⟩, True.intro⟩, step83736⟩, True.intro⟩, step83737⟩, True.intro⟩, step83738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47552 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67867
  decide +kernel

theorem step47553 : Forces 17 181 13 [1,3,0,10,0,0,11,9,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step25704 : Forces 17 181 12 [1,3,0,10,0,0,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47547⟩, True.intro⟩, step47548⟩, step47549⟩, True.intro⟩, True.intro⟩, step47550⟩, True.intro⟩, step47551⟩, step47552⟩, step47553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25705 : Forces 17 181 12 [1,3,0,10,0,0,0,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(262,p 0x86184d5a862d231682eaa6394834618830c2),(32,p 0x86174d5a862d231682eaa2394834618830c2),(59,p 0x86174d5a862d231682aaa2394834618830c2),(32,p 0x8616cc5a862d231682aaa239482c518828c2),(209,p 0x8616cc5a862d22d682aaa239482c518828c2),(128,p 0x8616cc5a862d22d682a89e31482c518828c2),(43,p 0x85d64c5a85ad22d682a89e31482c518828c2),(300,p 0x85d64c5a85ad22d682689a314824418820c2),(43,p 0x85b64c5a85ad22d682689a314824418820c2)] ?_
  decide +kernel

theorem step25706 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 10003 [(64,p 0x861418b1ec51931282eaa2414834618830c2),(449,p 0x861418b1cc51931282eaa2414834618830c2),(64,p 0x85d318b18c5172d282a89e31482c518828c2),(64,p 0x85b318b18c51729282689e31482c518828c2),(385,p 0x85b318b18c51729282689a314824418820c2),(128,p 0x36631825292269629481c318818c2)] ?_
  decide +kernel

theorem step47554 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47555 : Forces 17 181 13 [1,3,12,10,0,0,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47556 : Forces 17 181 13 [1,3,0,10,12,0,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(182,p 0x42835874d5a8c989417548314418834618830c2),(727,p 0x42835874d5a8c9694154c8314398834518828c2),(182,p 0x325ad4292922318c1c318818c2)] ?_
  decide +kernel

theorem step47557 : Forces 17 181 13 [1,3,0,10,0,12,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(299,p 0x42835884e5a8c98941728e622414834618830c2),(214,p 0x42835874d5a8c98941728e622414834618830c2),(384,p 0x42735864c5a8b94941320e61e314824418820c2),(129,p 0x426b5864c5a8a94941120e61a314824418820c2),(128,p 0x3e6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step83739 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83740 : Forces 17 181 15 [1,3,14,10,0,0,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step83741 : Forces 17 181 15 [1,3,0,10,14,0,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131485 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131486 : Forces 17 181 17 [1,3,16,10,0,14,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step131487 : Forces 17 181 17 [1,3,0,10,16,14,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step131488 : Forces 17 181 17 [1,3,0,10,0,14,12,9,16,6,0,11,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131489 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,6,16,11,0,8,5,2] [] Required := by
  refine priced 10001 [(500,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(167,p 0x8506b06b5664b4a0524e25262239482c518828c2),(83,p 0x2139ac2e525025271a314824418820c2),(333,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step131490 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,6,0,11,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 35 ?_
  decide +kernel

theorem step104325 : Forces 17 181 16 [1,3,0,10,0,14,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131486⟩, True.intro⟩, step131487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131488⟩, True.intro⟩, step131489⟩, True.intro⟩, step131490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83742 : Forces 17 181 15 [1,3,0,10,0,14,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104325
  decide +kernel

theorem step83743 : Forces 17 181 15 [1,3,0,10,0,0,12,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83744 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,6,14,11,0,8,5,2] [] Required := by
  refine priced 9999 [(569,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(81,p 0x10a0d60d6acc96940a49c8a239482c518828c2),(163,p 0x84d6b0b94940949c89a294824418820c2),(81,p 0x735a5ca4a079a294824418820c2),(163,p 0x735a5494a079a294824418820c2)] ?_
  decide +kernel

theorem step83745 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67868 : Forces 17 181 14 [1,3,0,10,0,0,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83740⟩, True.intro⟩, step83741⟩, step83742⟩, True.intro⟩, True.intro⟩, step83743⟩, True.intro⟩, step83744⟩, True.intro⟩, step83745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47558 : Forces 17 181 13 [1,3,0,10,0,0,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67868
  decide +kernel

theorem step47559 : Forces 17 181 13 [1,3,0,10,0,0,0,9,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(103,p 0x42835874d5a862d231682aaa2394834618830c2),(309,p 0x42835874d5a862d231682aaa2394834518828c2),(103,p 0x4283586cc5a862d231682aaa2394834518828c2),(413,p 0x4283586cc5a862d231682a99e31482c518828c2),(103,p 0x42835864c5a862d231682a99e31482c518828c2)] ?_
  decide +kernel

theorem step47560 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 10000 [(565,p 0x42835841ab1cd51931282eaa2414834618830c2),(113,p 0x109cd6192d282a89e31482c518828c2),(226,p 0x109ad61729282689e294824418820c2),(282,p 0x1ad6894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47561 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25707 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step47554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47555⟩, True.intro⟩, step47556⟩, step47557⟩, step47558⟩, True.intro⟩, step47559⟩, True.intro⟩, step47560⟩, True.intro⟩, step47561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25708 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 9999 [(17,p 0x430a0b51d35282eaa2414834618830c2),(188,p 0x4309cb5192d282eaa2414834618830c2),(17,p 0x4309cb5192d282eaa2394834618830c2),(468,p 0x42e9ab5192d282a9a2394834518828c2),(11,p 0x42d98b51729282689e314824418820c2),(47,p 0x36c98b51729282689e314824418820c2),(316,p 0x36c98b51729282689e294824418820c2),(11,p 0x36c98b51729282279a294824418820c2),(57,p 0x32b96b51729282279a294824418820c2)] ?_
  decide +kernel

theorem step10415 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25701⟩, True.intro⟩, step25702⟩, step25703⟩, step25704⟩, True.intro⟩, step25705⟩, True.intro⟩, step25706⟩, step25707⟩, step25708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
