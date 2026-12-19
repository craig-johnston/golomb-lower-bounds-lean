import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27407 : Forces 17 181 12 [1,3,10,0,0,8,0,9,0,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98941728e62678c41862083102),(4,p 0x218506b10b6c96941728e62278c41862083102),(12,p 0x218506b0eb6c96941524e62278c41852082902),(8,p 0x2184d6b0cb2b94941320e61e58841842082102),(4,p 0x2135ad32b9494911ce61a2108),(2,p 0x84d6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step27408 : Forces 17 181 12 [1,3,10,11,0,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b64b4a0a9273111ca40c51852882942),(769,p 0x85b35ac32baa4a50447398314a)] ?_
  decide +kernel

theorem step27409 : Forces 17 181 12 [1,3,10,0,11,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(599,p 0x10c2835885b64c4a0b94730939478c41862083102),(60,p 0x10c2835875b64a4a0a92730839478c41862083102),(119,p 0x10c283586d954a4a0992730839468a41852082902),(120,p 0x216cd6b0caa4a524473982108),(240,p 0x2135ad2ea92948739c2108),(60,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step50001 : Forces 17 181 13 [1,3,10,0,0,8,11,9,0,0,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b64c4a05a4e29262678c41862083102),(4,p 0x10c2835885b64b4a05a4e29262278c41862083102),(12,p 0x10c2835875b64b4a0524e25262278c41852082902),(8,p 0x86135ac32cae525025271e58841842082102),(4,p 0x426b5a65729291a2108),(2,p 0x426b5a5d52529162108)] ?_
  decide +kernel

theorem step50002 : Forces 17 181 13 [1,3,10,12,0,8,11,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3adb25a5029271293111ca40c51852882942),(769,p 0x10b66b586575494a0314a)] ?_
  decide +kernel

theorem step50003 : Forces 17 181 13 [1,3,10,0,12,8,11,9,0,0,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step50004 : Forces 17 181 13 [1,3,10,0,0,8,11,9,12,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(391,p 0x86141ac42d98a48c5205a8e29462678c41862083102),(112,p 0x86141ac3ad98a48c520528e29462678c41862083102),(279,p 0x430a0d61b64c524529029472268a41842082102),(168,p 0x10ba6b5865729491a48841842082102),(167,p 0x10b66b5865729491a48841842082102),(168,p 0x10b66b5865529491a2108)] ?_
  decide +kernel

theorem step105848 : Forces 17 181 16 [1,3,10,0,0,8,11,9,0,12,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step105849 : Forces 17 181 16 [1,3,10,15,0,8,11,9,0,12,0,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step105850 : Forces 17 181 16 [1,3,10,0,15,8,11,9,0,12,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0x430a0d621416a366250312714930a49488e41872083902),(209,p 0x430a0d621356a326250292714930949478e41862083102),(208,p 0x218506b0d9ab519292814938a49878c41862083102),(833,p 0x85b35ac18b58a4a42108)] ?_
  decide +kernel

theorem step105851 : Forces 17 181 16 [1,3,10,0,0,8,11,9,15,12,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(192,p 0x430a0d621396a1ab48c5a062ce2d662688e41872083902),(467,p 0x10c283586cd5a862d22d682278c41852082902),(83,p 0x86141ac3662d431691e68a41842082102),(55,p 0x42d9ad6192d6a1a48841842082102),(796,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step105852 : Forces 17 181 16 [1,3,10,0,0,8,11,9,0,12,15,6,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x430a0d6106ac73546cc4a0624e29262688e41872083902),(268,p 0x430a0d60d6ac6b5464b4a0524e25262268a41852082902),(179,p 0x42d9ad61525281a48841842082102),(267,p 0x42d9ad6132528162108),(536,p 0x10b66b582529162108)] ?_
  decide +kernel

theorem step105853 : Forces 17 181 16 [1,3,10,0,0,8,11,9,0,12,0,6,15,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x42839a41cc426ad464c4a0524e29262278c41862083102),(1,p 0x42839a41cc366ad45ca4a0524e25262268a41842082102)] ?_
  decide +kernel

theorem step105854 : Forces 17 181 16 [1,3,10,0,0,8,11,9,0,12,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step85726 : Forces 17 181 15 [1,3,10,0,0,8,11,9,0,12,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105849⟩, step105850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105851⟩, True.intro⟩, step105852⟩, True.intro⟩, step105853⟩, step105854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69309 : Forces 17 181 14 [1,3,10,0,0,8,11,9,0,12,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step85726
  decide +kernel

theorem step50005 : Forces 17 181 13 [1,3,10,0,0,8,11,9,0,12,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step69309
  decide +kernel

theorem step50006 : Forces 17 181 13 [1,3,10,0,0,8,11,9,0,0,12,6,0,0,5,2] [] Required := by
  refine priced 10002 [(91,p 0x86141ac20d5a16cd4a0624e31262688e41872083902),(227,p 0x86141ac20d59b64c4a05a4e29262678c41862083102),(364,p 0x86141ac20d59b64b4a05a4e29262278c41862083102),(45,p 0x10b66b5865525281648841842082102),(409,p 0x109ad6952529162108),(182,p 0x3a6b5a5494a42108)] ?_
  decide +kernel

theorem step50007 : Forces 17 181 13 [1,3,10,0,0,8,11,9,0,0,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(315,p 0x850734839885b64c4a05a4e29262678c41862083102),(472,p 0x850734839875b64b4a0524e25262278c41852082902),(158,p 0x42839a3dcc36caa525025271a48841842082102),(79,p 0x839c5d52529162108),(315,p 0x5294)] ?_
  decide +kernel

theorem step50008 : Forces 17 181 13 [1,3,10,0,0,8,11,9,0,0,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step27410 : Forces 17 181 12 [1,3,10,0,0,8,11,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50002⟩, step50003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50004⟩, step50005⟩, step50006⟩, True.intro⟩, step50007⟩, step50008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27411 : Forces 17 181 12 [1,3,10,0,0,8,0,9,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(328,p 0x10c2835885b314918a41728e62678c41862083102),(164,p 0x10c283587db314918a41528e62278c41862083102),(164,p 0x10c2835875b314918a41528e62268c41862083102),(164,p 0x10c27358659294914a41320e61a48841842082102),(491,p 0x216cd6b0caa52924473986922106)] ?_
  decide +kernel

theorem step50009 : Forces 17 181 13 [1,3,10,0,0,8,0,9,0,11,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50010 : Forces 17 181 13 [1,3,10,12,0,8,0,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50011 : Forces 17 181 13 [1,3,10,0,12,8,0,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step105855 : Forces 17 181 16 [1,3,10,0,0,8,12,9,0,11,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step105856 : Forces 17 181 16 [1,3,10,15,0,8,12,9,0,11,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step105857 : Forces 17 181 16 [1,3,10,0,15,8,12,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0d621356a3262502d2714930949478c41862083102),(357,p 0x430a0d61d356a325a50292714930949478c41862083102),(715,p 0x85b35ac18b5894a42108)] ?_
  decide +kernel

theorem step105858 : Forces 17 181 16 [1,3,10,0,0,8,12,9,15,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d22d682278c41852082902),(769,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step105859 : Forces 17 181 16 [1,3,10,0,0,8,12,9,0,11,15,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step105860 : Forces 17 181 16 [1,3,10,0,0,8,12,9,0,11,0,6,15,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step105861 : Forces 17 181 16 [1,3,10,0,0,8,12,9,0,11,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step85727 : Forces 17 181 15 [1,3,10,0,0,8,12,9,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105856⟩, step105857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105858⟩, True.intro⟩, step105859⟩, True.intro⟩, step105860⟩, step105861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69310 : Forces 17 181 14 [1,3,10,0,0,8,12,9,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step85727
  decide +kernel

theorem step50012 : Forces 17 181 13 [1,3,10,0,0,8,12,9,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step69310
  decide +kernel

theorem step50013 : Forces 17 181 13 [1,3,10,0,0,8,0,9,12,11,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(397,p 0x86141ac426ad4316918b41728e62678c41862083102),(133,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(265,p 0x86141ac3662d4316916b41528e62268a41852082902),(66,p 0x430a0d61b316a18b49320e61a58841842082102),(132,p 0x2174d6b0c96b51120e61a48841842082102),(398,p 0x739c)] ?_
  decide +kernel

theorem step50014 : Forces 17 181 13 [1,3,10,0,0,8,0,9,0,11,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50015 : Forces 17 181 13 [1,3,10,0,0,8,0,9,0,11,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x850734839884d5a8c98941728e62678c41862083102),(477,p 0x850734839874d5a8c96941524e62278c41852082902),(158,p 0x85073483986cc5a8a94941320e61a48841842082102)] ?_
  decide +kernel

theorem step105862 : Forces 17 181 16 [1,3,10,0,0,8,0,9,0,11,0,6,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step105863 : Forces 17 181 16 [1,3,10,15,0,8,0,9,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step105864 : Forces 17 181 16 [1,3,10,0,15,8,0,9,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a94730939478c41862083102)] ?_
  decide +kernel

theorem step133817 : Forces 17 181 17 [1,3,10,0,0,8,15,9,0,11,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133818 : Forces 17 181 17 [1,3,10,16,0,8,15,9,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step133819 : Forces 17 181 17 [1,3,10,0,16,8,15,9,0,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step133820 : Forces 17 181 17 [1,3,10,0,0,8,15,9,16,11,0,6,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835874d5a862d231682278c41862083102),(2,p 0xe9ad6192d6a1a48841842082102),(4,p 0x366b58316b1a2108)] ?_
  decide +kernel

theorem step133821 : Forces 17 181 17 [1,3,10,0,0,8,15,9,0,11,16,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step133822 : Forces 17 181 17 [1,3,10,0,0,8,15,9,0,11,0,6,16,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step105865 : Forces 17 181 16 [1,3,10,0,0,8,15,9,0,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step133817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133818⟩, step133819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133820⟩, True.intro⟩, step133821⟩, True.intro⟩, step133822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105866 : Forces 17 181 16 [1,3,10,0,0,8,0,9,15,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac3e6ad4316918b41528e62268c41862083102),(549,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(110,p 0x84e6b0c98b51320e61a58841842082102),(220,p 0x74d6b0c98b51120e61a48841842082102),(659,p 0x1b35ac18b5911ce61a2108)] ?_
  decide +kernel

theorem step105867 : Forces 17 181 16 [1,3,10,0,0,8,0,9,0,11,15,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step105868 : Forces 17 181 16 [1,3,10,0,0,8,0,9,0,11,0,6,15,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step85728 : Forces 17 181 15 [1,3,10,0,0,8,0,9,0,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step105862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105863⟩, step105864⟩, True.intro⟩, step105865⟩, True.intro⟩, step105866⟩, True.intro⟩, step105867⟩, True.intro⟩, step105868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69311 : Forces 17 181 14 [1,3,10,0,0,8,0,9,0,11,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step85728
  decide +kernel

theorem step50016 : Forces 17 181 13 [1,3,10,0,0,8,0,9,0,11,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step69311
  decide +kernel

theorem step27412 : Forces 17 181 12 [1,3,10,0,0,8,0,9,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50010⟩, step50011⟩, True.intro⟩, step50012⟩, True.intro⟩, step50013⟩, True.intro⟩, step50014⟩, True.intro⟩, step50015⟩, step50016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27413 : Forces 17 181 12 [1,3,10,0,0,8,0,9,0,0,11,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10c2835841ab36c98941728e62278c41862083102),(370,p 0x2135ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step27414 : Forces 17 181 12 [1,3,10,0,0,8,0,9,0,0,0,6,11,0,5,2] [] Required := by
  refine priced 61 [(1,p 0x10a0e6907310b6c98941728e62678c41862083102),(4,p 0x10a0e690730eb6c96941524e62278c41852082902),(1,p 0x10a0e690730db6b94941324e61e48841842082102)] ?_
  decide +kernel

theorem step27415 : Forces 17 181 12 [1,3,10,0,0,8,0,9,0,0,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step11064 : Forces 17 181 11 [1,3,10,0,0,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27408⟩, step27409⟩, True.intro⟩, step27410⟩, True.intro⟩, step27411⟩, step27412⟩, step27413⟩, True.intro⟩, step27414⟩, step27415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11065 : Forces 17 181 11 [1,3,0,10,0,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 204 [(12,p 0x218506b10b6c98941528e622414834618830c2),(2,p 0x218506b0db2c94941524e61e314824418820c2),(1,p 0x218506b0db2b94941324e61e314824418820c2),(7,p 0x2174d6b0cb2a94941320e61a294824418820c2),(2,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step11066 : Forces 17 181 11 [1,3,0,0,10,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(42,p 0x218506b10bac98941728e61472913c718838c2),(335,p 0x218506b10b6c98941728e612728f34618830c2),(42,p 0x218506b10b6c98941528e612728f34618830c2),(378,p 0x218506b0eb6c96941524e610728f34518828c2),(125,p 0x109ad6975494a488e73091c318818c2),(105,p 0x426b5a5d525290e73891c318818c2),(126,p 0x109ad6975494a439ce1c318818c2)] ?_
  decide +kernel

theorem step27416 : Forces 17 181 12 [1,3,0,0,0,8,10,9,0,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98940b49c524c4cf34618830c2),(4,p 0x218506b10b6c96940b49c524c44f34618830c2),(12,p 0x218506b0eb6c96940a49c4a4c44f34518828c2),(8,p 0x10c26b586595ca4a04a4e3cb24418820c2),(4,p 0x84d6b4cae52523491c318818c2),(2,p 0x84d6b4baa4a522c91c318818c2)] ?_
  decide +kernel

theorem step27417 : Forces 17 181 12 [1,3,11,0,0,8,10,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 1000003 [(11765,p 0x10c283588616cd4a0624e31262a89041882084102),(18823,p 0x10c2835885d64c4a05a4e29262688e41872083902),(2353,p 0x10c2835885b64c4a05a4e29262688e41862083102),(21177,p 0x10c283586d95ca4a0524e25262268a41842082102),(25882,p 0x86139ac36caa525025271e58841842082102),(9412,p 0x42e9ad6195d525281a48841842082102),(47059,p 0x10b66b586575494a06922106)] ?_
  decide +kernel

theorem step27418 : Forces 17 181 12 [1,3,0,11,0,8,10,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(521,p 0x10c2835885b64c4a05a4e292622414834618830c2),(139,p 0x10c283586d964a4a0524e25262239482c518828c2),(34,p 0x10c283586d95ca4a0524e25261e314824418820c2),(174,p 0x86139ac32caa525025271a294824418820c2),(208,p 0x85d35ac32caa4a5025271a294824418820c2),(139,p 0xe7385294)] ?_
  decide +kernel

theorem step27419 : Forces 17 181 12 [1,3,0,0,11,8,10,9,0,0,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step27420 : Forces 17 181 12 [1,3,0,0,0,8,10,9,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x10c2835885b314918a40b51c528c4d13c718838c2),(428,p 0x10c2835885b314918a40b51c528c4cf34618830c2),(171,p 0x86141ac36c96a48a520528e3cd2c418820c2),(342,p 0x4309ad61964b52452903cb24418820c2),(85,p 0x2135ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step50017 : Forces 17 181 13 [1,3,0,0,0,8,10,9,0,11,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69312 : Forces 17 181 14 [1,3,12,0,0,8,10,9,0,11,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69313 : Forces 17 181 14 [1,3,12,13,0,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x430a0d621396a366250312714931320a40e51872883942),(209,p 0x430a0d61b356a325a50292712931118a40a51852882942),(244,p 0x430a0d61b316a325250292712931118a40a51852882942),(139,p 0x85b35ac325ad45494a0314a),(209,p 0x216cd6b062d64c94a0294a),(418,p 0x85b35ac18b5894a4294a)] ?_
  decide +kernel

theorem step69314 : Forces 17 181 14 [1,3,12,0,13,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(279,p 0x430a0d621396a366250312714930949488e41872083902),(209,p 0x218506b0d9ab5192d2814938949868a41852082902),(244,p 0x218506b0d98b519292814938949868a41852082902),(139,p 0x85b35ac325ad45494a048841842082102),(209,p 0x216cd6b062d64c94a02108),(418,p 0x85b35ac18b5894a42108)] ?_
  decide +kernel

theorem step69315 : Forces 17 181 14 [1,3,12,0,0,8,10,9,13,11,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step69316 : Forces 17 181 14 [1,3,12,0,0,8,10,9,0,11,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69317 : Forces 17 181 14 [1,3,12,0,0,8,10,9,0,11,0,6,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step69318 : Forces 17 181 14 [1,3,12,0,0,8,10,9,0,11,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step50018 : Forces 17 181 13 [1,3,12,0,0,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69313⟩, step69314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69315⟩, True.intro⟩, step69316⟩, True.intro⟩, step69317⟩, step69318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50019 : Forces 17 181 13 [1,3,0,12,0,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(270,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(491,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(10,p 0x86141ac3662d45ca4a0524e25261e314824418820c2),(58,p 0x430a0d61b316a2a525025271e314824418820c2),(240,p 0x85b35ac3262d45494a0314a24418820c2)] ?_
  decide +kernel

theorem step50020 : Forces 17 181 13 [1,3,0,0,12,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac426ad464c4a05a4e292612928f34618830c2),(1,p 0x430a0d61d356a325a50292712930f34518828c2),(1,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50021 : Forces 17 181 13 [1,3,0,0,0,8,10,9,12,11,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step50022 : Forces 17 181 13 [1,3,0,0,0,8,10,9,0,11,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50023 : Forces 17 181 13 [1,3,0,0,0,8,10,9,0,11,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step50024 : Forces 17 181 13 [1,3,0,0,0,8,10,9,0,11,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step27421 : Forces 17 181 12 [1,3,0,0,0,8,10,9,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50018⟩, step50019⟩, step50020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50021⟩, True.intro⟩, step50022⟩, True.intro⟩, step50023⟩, step50024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27422 : Forces 17 181 12 [1,3,0,0,0,8,10,9,0,0,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(78,p 0x10c2835841ab42d9a940c49c624c4d13c718838c2),(207,p 0x10c2835841ab36c98940b49c524c4cf34618830c2),(78,p 0x10c2835841ab36c98940b49c524c44f34618830c2),(260,p 0x10c2835841ab36c96940b49c524c44f34618830c2),(77,p 0x10c2835841ab36c96940b49c524c44f34518828c2),(52,p 0x216cd6b0caa4a502c924418820c2),(402,p 0x2135ad2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step27423 : Forces 17 181 12 [1,3,0,0,0,8,10,9,0,0,0,6,11,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x10a0e6907310c2d9a940c49c5a4c4d134618830c2),(89,p 0x10a0e6907310b6c98940b49c524c4cf34618830c2),(59,p 0x10a0e6907310b6c96940b49c524c44f34618830c2),(636,p 0x10a0e690730eb6c96940a49c4a4c44f34518828c2),(163,p 0x10a0e690730db6b94940a49c4a4c3cb24418820c2),(59,p 0x10738cae52523491c318818c2)] ?_
  decide +kernel

theorem step27424 : Forces 17 181 12 [1,3,0,0,0,8,10,9,0,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step11067 : Forces 17 181 11 [1,3,0,0,0,8,10,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27417⟩, step27418⟩, step27419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27420⟩, step27421⟩, step27422⟩, True.intro⟩, step27423⟩, step27424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11068 : Forces 17 181 11 [1,3,0,0,0,8,0,9,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(506,p 0x218506b10b6629231482e51cc4cf34618830c2),(35,p 0x218506b0eb262922d482a51cc44f34618830c2),(121,p 0x218506b0db262922d482a51cc44d2c518828c2),(35,p 0x218506b0db262922d482a49cc44d2c518828c2),(25,p 0x218506b0db25a9229482649cc3cd2c518828c2),(196,p 0x2184e6b0cb25a9229482641cc34b24418820c2),(45,p 0x10ba6b5865529492641cc34b24418820c2),(133,p 0x426b5a5ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step27425 : Forces 17 181 12 [1,3,0,0,0,8,0,9,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50025 : Forces 17 181 13 [1,3,11,0,0,8,0,9,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50026 : Forces 17 181 13 [1,3,11,12,0,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50027 : Forces 17 181 13 [1,3,11,0,12,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step69319 : Forces 17 181 14 [1,3,11,0,0,8,12,9,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69320 : Forces 17 181 14 [1,3,11,13,0,8,12,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step69321 : Forces 17 181 14 [1,3,11,0,13,8,12,9,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69322 : Forces 17 181 14 [1,3,11,0,0,8,12,9,13,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69323 : Forces 17 181 14 [1,3,11,0,0,8,12,9,0,10,13,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step69324 : Forces 17 181 14 [1,3,11,0,0,8,12,9,0,10,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69325 : Forces 17 181 14 [1,3,11,0,0,8,12,9,0,10,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step50028 : Forces 17 181 13 [1,3,11,0,0,8,12,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69320⟩, step69321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69322⟩, True.intro⟩, step69323⟩, True.intro⟩, step69324⟩, step69325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50029 : Forces 17 181 13 [1,3,11,0,0,8,0,9,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(397,p 0x86141ac426ad4316918b41728e62678c41862083102),(133,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(265,p 0x86141ac3662d4316916b41528e62268a41852082902),(66,p 0x430a0d61b316a18b49320e61a58841842082102),(132,p 0x2174d6b0c96b51120e61a48841842082102),(398,p 0x739c)] ?_
  decide +kernel

theorem step50030 : Forces 17 181 13 [1,3,11,0,0,8,0,9,0,10,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50031 : Forces 17 181 13 [1,3,11,0,0,8,0,9,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x850734839884d5a8c98941728e62678c41862083102),(477,p 0x850734839874d5a8c96941524e62278c41852082902),(158,p 0x85073483986cc5a8a94941320e61a48841842082102)] ?_
  decide +kernel

theorem step69326 : Forces 17 181 14 [1,3,11,0,0,8,0,9,0,10,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step69327 : Forces 17 181 14 [1,3,11,13,0,8,0,9,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step69328 : Forces 17 181 14 [1,3,11,0,13,8,0,9,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac4272d464c4a0a94730939488e41862083102),(357,p 0x2141ac4272d464c4a0a94730939478c41862083102),(715,p 0x94a439ce)] ?_
  decide +kernel

theorem step69329 : Forces 17 181 14 [1,3,11,0,0,8,13,9,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step69330 : Forces 17 181 14 [1,3,11,0,0,8,0,9,13,10,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(323,p 0x109cd619316a16b49320e61a58841842082102),(322,p 0x6cd6b0c96b5111ce61a2108),(323,p 0x35ad16b5911ce61a2108)] ?_
  decide +kernel

theorem step69331 : Forces 17 181 14 [1,3,11,0,0,8,0,9,0,10,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step69332 : Forces 17 181 14 [1,3,11,0,0,8,0,9,0,10,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50032 : Forces 17 181 13 [1,3,11,0,0,8,0,9,0,10,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step69326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69327⟩, step69328⟩, True.intro⟩, step69329⟩, True.intro⟩, step69330⟩, True.intro⟩, step69331⟩, True.intro⟩, step69332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27426 : Forces 17 181 12 [1,3,11,0,0,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50026⟩, step50027⟩, True.intro⟩, step50028⟩, True.intro⟩, step50029⟩, True.intro⟩, step50030⟩, True.intro⟩, step50031⟩, step50032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27427 : Forces 17 181 12 [1,3,0,11,0,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(312,p 0x10c2835884e5a8c98941728e622414834618830c2),(313,p 0x10c2835874d5a8c98941528e622414834618830c2),(104,p 0x10c283586cc5a8b94941524e61e314824418820c2),(104,p 0x10c2735864c5a8a94941320e61a294824418820c2),(209,p 0x42e9ad619316a2a5250448398314a24418820c2)] ?_
  decide +kernel

theorem step27428 : Forces 17 181 12 [1,3,0,0,11,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 115 [(2,p 0x10c2835884e5a8c98941728e61472913c618830c2),(2,p 0x10c2835884d5a8c98941728e612728f34618830c2),(2,p 0x10c2835884d5a8c98941528e612728f34618830c2),(3,p 0x10c2835874d5a8c96941524e610728f34518828c2),(1,p 0x216cd6b05ad625292239cc1c318818c2)] ?_
  decide +kernel

theorem step50033 : Forces 17 181 13 [1,3,0,0,0,8,11,9,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69333 : Forces 17 181 14 [1,3,12,0,0,8,11,9,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69334 : Forces 17 181 14 [1,3,12,13,0,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step69335 : Forces 17 181 14 [1,3,12,0,13,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x430a0d621396a3262502d2714930a49488e41872083902),(435,p 0x430a0d621356a3262502d2714930949478c41862083102),(652,p 0x85b35ac16b5894a42108)] ?_
  decide +kernel

theorem step69336 : Forces 17 181 14 [1,3,12,0,0,8,11,9,13,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69337 : Forces 17 181 14 [1,3,12,0,0,8,11,9,0,10,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69338 : Forces 17 181 14 [1,3,12,0,0,8,11,9,0,10,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step69339 : Forces 17 181 14 [1,3,12,0,0,8,11,9,0,10,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step50034 : Forces 17 181 13 [1,3,12,0,0,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69334⟩, step69335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69336⟩, True.intro⟩, step69337⟩, True.intro⟩, step69338⟩, step69339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50035 : Forces 17 181 13 [1,3,0,12,0,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(270,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(491,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(10,p 0x86141ac3662d45ca4a0524e25261e314824418820c2),(58,p 0x430a0d61b316a2a525025271e314824418820c2),(240,p 0x85b35ac3262d45494a0314a24418820c2)] ?_
  decide +kernel

theorem step50036 : Forces 17 181 13 [1,3,0,0,12,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step50037 : Forces 17 181 13 [1,3,0,0,0,8,11,9,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step50038 : Forces 17 181 13 [1,3,0,0,0,8,11,9,0,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step50039 : Forces 17 181 13 [1,3,0,0,0,8,11,9,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step50040 : Forces 17 181 13 [1,3,0,0,0,8,11,9,0,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step27429 : Forces 17 181 12 [1,3,0,0,0,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50034⟩, step50035⟩, step50036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50037⟩, True.intro⟩, step50038⟩, True.intro⟩, step50039⟩, step50040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27430 : Forces 17 181 12 [1,3,0,0,0,8,0,9,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27431 : Forces 17 181 12 [1,3,0,0,0,8,0,9,0,10,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835841ab20d51b31283261cc4d13c718838c2),(48,p 0x10c2835841ab20d51b31282e51cc4cf34618830c2),(238,p 0x10c2835841ab1ad51931282e51cc4cf34618830c2),(48,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(238,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(190,p 0x42e9ad61525282241cc34924418820c2),(191,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27432 : Forces 17 181 12 [1,3,0,0,0,8,0,9,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(229,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(571,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(57,p 0x10a0e690730d9ab51729282a49cc44b24418820c2),(57,p 0x10a0e690730d9ab51729282641cc34924418820c2),(57,p 0x10a0e690730d98b51529282641cc34924418820c2)] ?_
  decide +kernel

theorem step50041 : Forces 17 181 13 [1,3,0,0,0,8,0,9,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50042 : Forces 17 181 13 [1,3,12,0,0,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50043 : Forces 17 181 13 [1,3,0,12,0,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(526,p 0x42835884d5a8c98941528e622414834618830c2),(88,p 0x4283587cd5a8c98941528e622394834618830c2),(88,p 0x4283586cc5a8c94941524e61e314824418820c2),(87,p 0x42735864c5a8b94941320e61a294824418820c2),(264,p 0x3a6b5864c5a8a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step50044 : Forces 17 181 13 [1,3,0,0,12,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(258,p 0x42835884d5a8c98941728e612729134618830c2),(194,p 0x42835884d5a8c98941728e612728f34618830c2),(193,p 0x42835884d5a8c98941528e612728f34618830c2),(65,p 0x42835884d5a8c96941528e610728f34618830c2),(64,p 0x42835864c5a8a94941320e610728d24418820c2),(129,p 0x1b35ac16b5894a488e73091c318818c2)] ?_
  decide +kernel

theorem step69340 : Forces 17 181 14 [1,3,0,0,0,8,12,9,0,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69341 : Forces 17 181 14 [1,3,13,0,0,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85729 : Forces 17 181 15 [1,3,0,13,0,8,12,9,0,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85730 : Forces 17 181 15 [1,3,14,13,0,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85731 : Forces 17 181 15 [1,3,0,13,14,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step85732 : Forces 17 181 15 [1,3,0,13,0,8,12,9,14,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85733 : Forces 17 181 15 [1,3,0,13,0,8,12,9,0,10,14,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85734 : Forces 17 181 15 [1,3,0,13,0,8,12,9,0,10,0,6,14,11,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step69342 : Forces 17 181 14 [1,3,0,13,0,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85730⟩, True.intro⟩, step85731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85732⟩, True.intro⟩, step85733⟩, True.intro⟩, step85734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69343 : Forces 17 181 14 [1,3,0,0,13,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69344 : Forces 17 181 14 [1,3,0,0,0,8,12,9,13,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69345 : Forces 17 181 14 [1,3,0,0,0,8,12,9,0,10,13,6,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step69346 : Forces 17 181 14 [1,3,0,0,0,8,12,9,0,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 15 29 ?_
  decide +kernel

theorem step50045 : Forces 17 181 13 [1,3,0,0,0,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69341⟩, step69342⟩, step69343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69344⟩, True.intro⟩, step69345⟩, True.intro⟩, step69346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50046 : Forces 17 181 13 [1,3,0,0,0,8,0,9,12,10,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(345,p 0x42835884d5a862d231682e51cc4cf34618830c2),(86,p 0x4283586cc5a862d22d682a51cc44d34518828c2),(431,p 0x4283586cc5a862d22d682a49cc3cd2c518828c2),(86,p 0x2141ac3262d431692a49cc3cd2c418820c2),(173,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step50047 : Forces 17 181 13 [1,3,0,0,0,8,0,9,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50048 : Forces 17 181 13 [1,3,0,0,0,8,0,9,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27433 : Forces 17 181 12 [1,3,0,0,0,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50042⟩, step50043⟩, step50044⟩, True.intro⟩, step50045⟩, True.intro⟩, step50046⟩, True.intro⟩, step50047⟩, True.intro⟩, step50048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11069 : Forces 17 181 11 [1,3,0,0,0,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27426⟩, step27427⟩, step27428⟩, True.intro⟩, step27429⟩, True.intro⟩, step27430⟩, True.intro⟩, step27431⟩, True.intro⟩, step27432⟩, step27433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11070 : Forces 17 181 11 [1,3,0,0,0,8,0,9,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(60,p 0x218506b083567d931282e51cc4d134618830c2),(351,p 0x218506b083566d931282e51cc4cf34618830c2),(60,p 0x218506b083566d931282e51cc44f34618830c2),(217,p 0x218506b083566d92d282e51cc44f34618830c2),(37,p 0x2184e6b06b5665725282641cc34924418820c2),(169,p 0x10ba6b5865525282241cc34924418820c2),(120,p 0x109ad69725292239cc2c91c318818c2),(49,p 0x426b5a5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step11071 : Forces 17 181 11 [1,3,0,0,0,8,0,9,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x2141cd20e6216d931282e51cc4cf34618830c2),(477,p 0x2141cd20e61d6d92d282a49cc44f34518828c2),(158,p 0x2141cd20e61b65529282641cc34924418820c2),(318,p 0x739c18c6)] ?_
  decide +kernel

end Pure17L181
