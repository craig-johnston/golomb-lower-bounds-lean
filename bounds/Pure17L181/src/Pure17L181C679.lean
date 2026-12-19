import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25052 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25053 : Forces 17 181 12 [1,3,11,0,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step25054 : Forces 17 181 12 [1,3,0,11,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(370,p 0x8506b109cb51931282eaa2414834618830c2),(371,p 0x8506b0d98b5192d282a9a239482c518828c2),(370,p 0x7cd6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step46354 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step46355 : Forces 17 181 13 [1,3,12,0,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46356 : Forces 17 181 13 [1,3,0,12,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(312,p 0x42835874d5a8c9894174c8314398834618830c2),(313,p 0x42835874d5a8c9694154c8314398834518828c2),(313,p 0x4283586cd5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step66942 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66943 : Forces 17 181 14 [1,3,13,0,11,12,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66944 : Forces 17 181 14 [1,3,0,13,11,12,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103751 : Forces 17 181 16 [1,3,0,0,11,12,13,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step156929 : Forces 17 181 18 [1,3,15,0,11,12,13,8,0,6,0,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156930 : Forces 17 181 18 [1,3,15,17,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step156931 : Forces 17 181 18 [1,3,15,0,11,12,13,8,17,6,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step156932 : Forces 17 181 18 [1,3,15,0,11,12,13,8,0,6,17,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step156933 : Forces 17 181 18 [1,3,15,0,11,12,13,8,0,6,0,10,17,9,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step130884 : Forces 17 181 17 [1,3,15,0,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step156929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156931⟩, True.intro⟩, step156932⟩, True.intro⟩, step156933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103752 : Forces 17 181 16 [1,3,15,0,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step130884
  decide +kernel

theorem step103753 : Forces 17 181 16 [1,3,0,15,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103754 : Forces 17 181 16 [1,3,0,0,11,12,13,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103755 : Forces 17 181 16 [1,3,0,0,11,12,13,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step103756 : Forces 17 181 16 [1,3,0,0,11,12,13,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step82696 : Forces 17 181 15 [1,3,0,0,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103752⟩, step103753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103754⟩, True.intro⟩, step103755⟩, True.intro⟩, step103756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66945 : Forces 17 181 14 [1,3,0,0,11,12,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82696
  decide +kernel

theorem step66946 : Forces 17 181 14 [1,3,0,0,11,12,0,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66947 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step66948 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step46357 : Forces 17 181 13 [1,3,0,0,11,12,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66943⟩, step66944⟩, True.intro⟩, True.intro⟩, step66945⟩, True.intro⟩, step66946⟩, True.intro⟩, step66947⟩, True.intro⟩, step66948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66949 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66950 : Forces 17 181 14 [1,3,13,0,11,0,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66951 : Forces 17 181 14 [1,3,0,13,11,0,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103757 : Forces 17 181 16 [1,3,0,0,11,13,12,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step156934 : Forces 17 181 18 [1,3,15,0,11,13,12,8,0,6,0,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156935 : Forces 17 181 18 [1,3,15,17,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step156936 : Forces 17 181 18 [1,3,15,0,11,13,12,8,17,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step156937 : Forces 17 181 18 [1,3,15,0,11,13,12,8,0,6,17,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step156938 : Forces 17 181 18 [1,3,15,0,11,13,12,8,0,6,0,10,17,9,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step130885 : Forces 17 181 17 [1,3,15,0,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step156934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156936⟩, True.intro⟩, step156937⟩, True.intro⟩, step156938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103758 : Forces 17 181 16 [1,3,15,0,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step130885
  decide +kernel

theorem step103759 : Forces 17 181 16 [1,3,0,15,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103760 : Forces 17 181 16 [1,3,0,0,11,13,12,8,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step103761 : Forces 17 181 16 [1,3,0,0,11,13,12,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step103762 : Forces 17 181 16 [1,3,0,0,11,13,12,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step82697 : Forces 17 181 15 [1,3,0,0,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103758⟩, step103759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103760⟩, True.intro⟩, step103761⟩, True.intro⟩, step103762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66952 : Forces 17 181 14 [1,3,0,0,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82697
  decide +kernel

theorem step66953 : Forces 17 181 14 [1,3,0,0,11,0,12,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac366ad4316918b40b59ca92628f2c518828c2),(702,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(175,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step66954 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10000 [(300,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac1cd58d6a8c98940b49c890628f2c518828c2),(331,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(30,p 0x2141ac1ad58d6a8c96940a49c890628d2c518828c2),(60,p 0x109ed60d6acc96940a49c890628d2c518828c2),(480,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step66955 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step46358 : Forces 17 181 13 [1,3,0,0,11,0,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66950⟩, step66951⟩, True.intro⟩, step66952⟩, True.intro⟩, True.intro⟩, step66953⟩, True.intro⟩, step66954⟩, True.intro⟩, step66955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46359 : Forces 17 181 13 [1,3,0,0,11,0,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(109,p 0x42835884d5a862d231682ea92629134618830c2),(108,p 0x42835884d5a862d231682ea92628f34618830c2),(109,p 0x42835874d5a862d231682ea92628f34618830c2),(109,p 0x42835874d5a862d231682aa92628f34518828c2),(108,p 0x42835874d5a862d231682a990628f34518828c2),(109,p 0x42835874d5a862d22d682a990628d2c518828c2),(109,p 0x4283586cd5a862d22d682a990628d2c518828c2),(109,p 0x4283586cc5a862d22d682a990628d2c518828c2),(326,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step46360 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(298,p 0x42835841ab20d51931282ea92629134618830c2),(327,p 0x42835841ab1cd51931282ea90629134618830c2),(30,p 0x42835835ab1ad5192d282a890628d2c518828c2),(238,p 0x6b5a5494a088c630b1c318818c2),(119,p 0x6b5a5494a088c63091c318818c2),(238,p 0x94a488c63091c318818c2),(149,p 0x78c63091c318818c2)] ?_
  decide +kernel

theorem step46361 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step25055 : Forces 17 181 12 [1,3,0,0,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step46354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46355⟩, step46356⟩, True.intro⟩, step46357⟩, step46358⟩, True.intro⟩, step46359⟩, True.intro⟩, step46360⟩, True.intro⟩, step46361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46362 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step46363 : Forces 17 181 13 [1,3,12,0,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66956 : Forces 17 181 14 [1,3,0,12,0,11,0,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66957 : Forces 17 181 14 [1,3,13,12,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66958 : Forces 17 181 14 [1,3,0,12,13,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103763 : Forces 17 181 16 [1,3,0,12,0,11,13,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103764 : Forces 17 181 16 [1,3,15,12,0,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103765 : Forces 17 181 16 [1,3,0,12,15,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103766 : Forces 17 181 16 [1,3,0,12,0,11,13,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103767 : Forces 17 181 16 [1,3,0,12,0,11,13,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103768 : Forces 17 181 16 [1,3,0,12,0,11,13,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step82698 : Forces 17 181 15 [1,3,0,12,0,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103764⟩, True.intro⟩, step103765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103766⟩, True.intro⟩, step103767⟩, True.intro⟩, step103768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66959 : Forces 17 181 14 [1,3,0,12,0,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82698
  decide +kernel

theorem step66960 : Forces 17 181 14 [1,3,0,12,0,11,0,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(11,p 0x2141ac4282d4356918b4192ce626414834618830c2),(11,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(582,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(11,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(242,p 0x2141ac3662d4316916b41528e61e314824418820c2),(198,p 0x109ad619316a18b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step66961 : Forces 17 181 14 [1,3,0,12,0,11,0,8,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66962 : Forces 17 181 14 [1,3,0,12,0,11,0,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step46364 : Forces 17 181 13 [1,3,0,12,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66957⟩, True.intro⟩, step66958⟩, True.intro⟩, step66959⟩, True.intro⟩, step66960⟩, True.intro⟩, step66961⟩, True.intro⟩, step66962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66963 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66964 : Forces 17 181 14 [1,3,13,0,12,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66965 : Forces 17 181 14 [1,3,0,13,12,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103769 : Forces 17 181 16 [1,3,0,0,12,11,13,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step156939 : Forces 17 181 18 [1,3,15,0,12,11,13,8,0,6,0,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156940 : Forces 17 181 18 [1,3,15,17,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 2 4 5 8 32 ?_
  decide +kernel

theorem step156941 : Forces 17 181 18 [1,3,15,0,12,11,13,8,17,6,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step156942 : Forces 17 181 18 [1,3,15,0,12,11,13,8,0,6,17,10,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step156943 : Forces 17 181 18 [1,3,15,0,12,11,13,8,0,6,0,10,17,9,5,2] [] Required := by
  refine collision 4 7 11 14 36 ?_
  decide +kernel

theorem step130886 : Forces 17 181 17 [1,3,15,0,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step156939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156941⟩, True.intro⟩, step156942⟩, True.intro⟩, step156943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103770 : Forces 17 181 16 [1,3,15,0,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step130886
  decide +kernel

theorem step103771 : Forces 17 181 16 [1,3,0,15,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103772 : Forces 17 181 16 [1,3,0,0,12,11,13,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103773 : Forces 17 181 16 [1,3,0,0,12,11,13,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103774 : Forces 17 181 16 [1,3,0,0,12,11,13,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step82699 : Forces 17 181 15 [1,3,0,0,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103770⟩, step103771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103772⟩, True.intro⟩, step103773⟩, True.intro⟩, step103774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66966 : Forces 17 181 14 [1,3,0,0,12,11,13,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82699
  decide +kernel

theorem step66967 : Forces 17 181 14 [1,3,0,0,12,11,0,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66968 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step66969 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step46365 : Forces 17 181 13 [1,3,0,0,12,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66964⟩, step66965⟩, True.intro⟩, True.intro⟩, step66966⟩, True.intro⟩, step66967⟩, True.intro⟩, step66968⟩, True.intro⟩, step66969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66970 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66971 : Forces 17 181 14 [1,3,13,0,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103775 : Forces 17 181 16 [1,3,0,13,0,11,12,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103776 : Forces 17 181 16 [1,3,15,13,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step103777 : Forces 17 181 16 [1,3,0,13,15,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103778 : Forces 17 181 16 [1,3,0,13,0,11,12,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step103779 : Forces 17 181 16 [1,3,0,13,0,11,12,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103780 : Forces 17 181 16 [1,3,0,13,0,11,12,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82700 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103776⟩, True.intro⟩, step103777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103778⟩, True.intro⟩, step103779⟩, True.intro⟩, step103780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66972 : Forces 17 181 14 [1,3,0,13,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82700
  decide +kernel

theorem step103781 : Forces 17 181 16 [1,3,0,0,13,11,12,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step156944 : Forces 17 181 18 [1,3,15,0,13,11,12,8,0,6,0,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156945 : Forces 17 181 18 [1,3,15,17,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step156946 : Forces 17 181 18 [1,3,15,0,13,11,12,8,17,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156947 : Forces 17 181 18 [1,3,15,0,13,11,12,8,0,6,17,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step156948 : Forces 17 181 18 [1,3,15,0,13,11,12,8,0,6,0,10,17,9,5,2] [] Required := by
  refine collision 5 8 12 15 31 ?_
  decide +kernel

theorem step130887 : Forces 17 181 17 [1,3,15,0,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step156944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156946⟩, True.intro⟩, step156947⟩, True.intro⟩, step156948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103782 : Forces 17 181 16 [1,3,15,0,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step130887
  decide +kernel

theorem step103783 : Forces 17 181 16 [1,3,0,15,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103784 : Forces 17 181 16 [1,3,0,0,13,11,12,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step103785 : Forces 17 181 16 [1,3,0,0,13,11,12,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103786 : Forces 17 181 16 [1,3,0,0,13,11,12,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82701 : Forces 17 181 15 [1,3,0,0,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103782⟩, step103783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103784⟩, True.intro⟩, step103785⟩, True.intro⟩, step103786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66973 : Forces 17 181 14 [1,3,0,0,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82701
  decide +kernel

theorem step66974 : Forces 17 181 14 [1,3,0,0,0,11,12,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step66975 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step66976 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step46366 : Forces 17 181 13 [1,3,0,0,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66971⟩, step66972⟩, step66973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66974⟩, True.intro⟩, step66975⟩, True.intro⟩, step66976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46367 : Forces 17 181 13 [1,3,0,0,0,11,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 9997 [(317,p 0x42835874d5a862d231682a51cc44f34518828c2),(318,p 0x42835874d5a862d231682a51cc44d34518828c2),(317,p 0x4283586cc5a862d231682a51cc44d34518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46368 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(301,p 0x42835841ab20d51931283259cc4d134618830c2),(50,p 0x42835841ab1cd51931282e51cc45134618830c2),(251,p 0x42835841ab1ad51931282e51cc44f34618830c2),(50,p 0x42835841ab1ad51931282a49cc44f34618830c2),(150,p 0xe9ad61529282241cc34b24418820c2),(125,p 0x1ad6894a439ce2c91c318818c2),(301,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46369 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25056 : Forces 17 181 12 [1,3,0,0,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step46362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46363⟩, step46364⟩, step46365⟩, True.intro⟩, step46366⟩, True.intro⟩, step46367⟩, True.intro⟩, step46368⟩, True.intro⟩, step46369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46370 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46371 : Forces 17 181 13 [1,3,12,0,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66977 : Forces 17 181 14 [1,3,0,12,0,0,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step66978 : Forces 17 181 14 [1,3,13,12,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66979 : Forces 17 181 14 [1,3,0,12,13,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103787 : Forces 17 181 16 [1,3,0,12,0,13,11,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103788 : Forces 17 181 16 [1,3,15,12,0,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103789 : Forces 17 181 16 [1,3,0,12,15,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103790 : Forces 17 181 16 [1,3,0,12,0,13,11,8,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103791 : Forces 17 181 16 [1,3,0,12,0,13,11,8,0,6,15,10,0,9,5,2] [] Required := by
  refine priced 10002 [(145,p 0x10a0d6106ac835464c4a0624e2d262641483c718838c2),(435,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(290,p 0x1f35ac2a525025271a294824418820c2),(144,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step103792 : Forces 17 181 16 [1,3,0,12,0,13,11,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step82702 : Forces 17 181 15 [1,3,0,12,0,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103788⟩, True.intro⟩, step103789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103790⟩, True.intro⟩, step103791⟩, True.intro⟩, step103792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66980 : Forces 17 181 14 [1,3,0,12,0,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82702
  decide +kernel

theorem step66981 : Forces 17 181 14 [1,3,0,12,0,0,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66982 : Forces 17 181 14 [1,3,0,12,0,0,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66983 : Forces 17 181 14 [1,3,0,12,0,0,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step46372 : Forces 17 181 13 [1,3,0,12,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66978⟩, True.intro⟩, step66979⟩, step66980⟩, True.intro⟩, True.intro⟩, step66981⟩, True.intro⟩, step66982⟩, True.intro⟩, step66983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66984 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66985 : Forces 17 181 14 [1,3,13,0,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66986 : Forces 17 181 14 [1,3,0,13,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103793 : Forces 17 181 16 [1,3,0,0,12,13,11,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step103794 : Forces 17 181 16 [1,3,15,0,12,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103795 : Forces 17 181 16 [1,3,0,15,12,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103796 : Forces 17 181 16 [1,3,0,0,12,13,11,8,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step103797 : Forces 17 181 16 [1,3,0,0,12,13,11,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step103798 : Forces 17 181 16 [1,3,0,0,12,13,11,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step82703 : Forces 17 181 15 [1,3,0,0,12,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103794⟩, step103795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103796⟩, True.intro⟩, step103797⟩, True.intro⟩, step103798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66987 : Forces 17 181 14 [1,3,0,0,12,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82703
  decide +kernel

theorem step66988 : Forces 17 181 14 [1,3,0,0,12,0,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66989 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66990 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step46373 : Forces 17 181 13 [1,3,0,0,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66985⟩, step66986⟩, True.intro⟩, step66987⟩, True.intro⟩, True.intro⟩, step66988⟩, True.intro⟩, step66989⟩, True.intro⟩, step66990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66991 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66992 : Forces 17 181 14 [1,3,13,0,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103799 : Forces 17 181 16 [1,3,0,13,0,12,11,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103800 : Forces 17 181 16 [1,3,15,13,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103801 : Forces 17 181 16 [1,3,0,13,15,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103802 : Forces 17 181 16 [1,3,0,13,0,12,11,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step103803 : Forces 17 181 16 [1,3,0,13,0,12,11,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103804 : Forces 17 181 16 [1,3,0,13,0,12,11,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82704 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103800⟩, True.intro⟩, step103801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103802⟩, True.intro⟩, step103803⟩, True.intro⟩, step103804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66993 : Forces 17 181 14 [1,3,0,13,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82704
  decide +kernel

theorem step103805 : Forces 17 181 16 [1,3,0,0,13,12,11,8,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step103806 : Forces 17 181 16 [1,3,15,0,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step103807 : Forces 17 181 16 [1,3,0,15,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103808 : Forces 17 181 16 [1,3,0,0,13,12,11,8,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step103809 : Forces 17 181 16 [1,3,0,0,13,12,11,8,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step103810 : Forces 17 181 16 [1,3,0,0,13,12,11,8,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82705 : Forces 17 181 15 [1,3,0,0,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103806⟩, step103807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103808⟩, True.intro⟩, step103809⟩, True.intro⟩, step103810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66994 : Forces 17 181 14 [1,3,0,0,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82705
  decide +kernel

theorem step66995 : Forces 17 181 14 [1,3,0,0,0,12,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66996 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step66997 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step46374 : Forces 17 181 13 [1,3,0,0,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66992⟩, step66993⟩, step66994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66995⟩, True.intro⟩, step66996⟩, True.intro⟩, step66997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46375 : Forces 17 181 13 [1,3,0,0,0,0,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step46376 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46377 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step25057 : Forces 17 181 12 [1,3,0,0,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step46370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46371⟩, step46372⟩, step46373⟩, step46374⟩, True.intro⟩, True.intro⟩, step46375⟩, True.intro⟩, step46376⟩, True.intro⟩, step46377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25058 : Forces 17 181 12 [1,3,0,0,0,0,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(106,p 0x8506b10a0b50d5a462d06554cf34618830c2),(159,p 0x8506b109ab50c5a462d05d54cf34618830c2),(291,p 0x8506b0d98b50c5a462d055544d2c518828c2),(132,p 0x8506b0c98b50c5a45ad055544d2c518828c2),(291,p 0x8506b0c98b50c5a45ad05513cd2c518828c2),(26,p 0x35ad325ad444f3491c318818c2),(106,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step25059 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(333,p 0x8506b0835641aa3262506554d134618830c2),(334,p 0x8506b0835635aa3262505d544f34618830c2),(333,p 0xd6b44a5244d2c91c318818c2),(333,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25060 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10211 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step25052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25053⟩, step25054⟩, step25055⟩, step25056⟩, step25057⟩, True.intro⟩, step25058⟩, True.intro⟩, step25059⟩, True.intro⟩, step25060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10212 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 10004 [(35,p 0x861416a3662505d54d134618830c2),(182,p 0x861416a325a505d54d134618830c2),(35,p 0x861416a325a505d54cf34618830c2),(147,p 0x85b356a2e5a5055344d2c518828c2),(235,p 0x85b356a2e5a505513cd2c518828c2),(399,p 0x759316a2e52504d13cd24418820c2),(87,p 0x6592d6a2a4a5044f34b1c318818c2),(208,p 0x6572d6a2a4a5044f34b1c318818c2),(87,p 0x195cb5a8525244f3491c318818c2)] ?_
  decide +kernel

end Pure17L181
