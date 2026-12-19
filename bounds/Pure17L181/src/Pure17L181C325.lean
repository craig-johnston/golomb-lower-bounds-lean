import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19687 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,0,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6cb25a0e29062678c41862083102),(4,p 0x218506b10b6cae5a0e29062278c41862083102),(12,p 0x218506b0eb6cae520e25062278c41852082902),(8,p 0x2184d6b0cb2baa4a0e21061e58841842082102),(4,p 0x426b5a65755121071a2108),(2,p 0x109ad6975532108162108)] ?_
  decide +kernel

theorem step19688 : Forces 17 181 12 [1,3,9,11,0,6,10,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b65729071283111ca40c51852882942),(769,p 0x42d9ad6195d54c841c314a)] ?_
  decide +kernel

theorem step19689 : Forces 17 181 12 [1,3,9,0,11,6,10,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10c2835885b6592d0714830941478c41862083102),(1,p 0x10c2835875b657290712830841478c41852082902),(1,p 0x426b5a5d54c84202108)] ?_
  decide +kernel

theorem step19690 : Forces 17 181 12 [1,3,9,0,0,6,10,11,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x10c2835885d6cc4a05a4e29262688e41872083902),(322,p 0x10c283586d95ca4a04a4e25262268a41842082102),(161,p 0x42d9ad6195d525281a48841842082102),(807,p 0x10b66b586575494a06922106),(322,p 0xd6b45294)] ?_
  decide +kernel

theorem step77918 : Forces 17 181 15 [1,3,9,0,0,6,10,0,11,0,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step77919 : Forces 17 181 15 [1,3,9,14,0,6,10,0,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step77920 : Forces 17 181 15 [1,3,9,0,14,6,10,0,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x86141ac42d9aa497290714830941478e41872083902),(435,p 0x86141ac3ad98a497290714830941478e41862083102),(435,p 0x84d6b4b94a5084202108),(1739,p 0x3a6b5a5ca5284210)] ?_
  decide +kernel

theorem step77921 : Forces 17 181 15 [1,3,9,0,0,6,10,14,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(325,p 0x86141ac42d9aa48c5205a8e29462678c41862083102),(238,p 0x86141ac3ad98a48b520528e29462678c41862083102),(86,p 0x2184e6b0db25a9229481e58841842082102),(455,p 0x10ba6b5865729491a48841842082102),(433,p 0x10b66b5865529491a2108)] ?_
  decide +kernel

theorem step97604 : Forces 17 181 16 [1,3,9,0,0,6,10,0,11,14,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97605 : Forces 17 181 16 [1,3,9,15,0,6,10,0,11,14,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97606 : Forces 17 181 16 [1,3,9,0,15,6,10,0,11,14,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step97607 : Forces 17 181 16 [1,3,9,0,0,6,10,15,11,14,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step97608 : Forces 17 181 16 [1,3,9,0,0,6,10,0,11,14,15,8,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106ac6b5435a9325a0e29062678e41862083102),(1,p 0x426b5a2108162108),(1,p 0xe9ad6884202108)] ?_
  decide +kernel

theorem step97609 : Forces 17 181 16 [1,3,9,0,0,6,10,0,11,14,0,8,15,0,5,2] [] Required := by
  refine priced 51 [(2,p 0x42839a41cc426ad4356932520e29062678c41862083102),(1,p 0x42839a41cc3a6ad431692e520e29062278c41862083102),(1,p 0x42839a41cc3662d431692a4a0e25061e68a41842082102),(1,p 0x42839a3dcc3662d42d692a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step97610 : Forces 17 181 16 [1,3,9,0,0,6,10,0,11,14,0,8,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step77922 : Forces 17 181 15 [1,3,9,0,0,6,10,0,11,14,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97605⟩, step97606⟩, True.intro⟩, True.intro⟩, step97607⟩, True.intro⟩, True.intro⟩, step97608⟩, True.intro⟩, step97609⟩, step97610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77923 : Forces 17 181 15 [1,3,9,0,0,6,10,0,11,0,14,8,0,0,5,2] [] Required := by
  refine priced 10001 [(597,p 0x86141ac20d59b3549325a0e29062678e41862083102),(299,p 0x2174d6b0b94a49321071a48841842082102),(447,p 0x84d6b452942108162108),(299,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step77924 : Forces 17 181 15 [1,3,9,0,0,6,10,0,11,0,0,8,14,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x850734839885b35492e520e29062678c41862083102),(1,p 0x85073483987db31492e520e29062278c41862083102),(2,p 0x85073473986d92d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step77925 : Forces 17 181 15 [1,3,9,0,0,6,10,0,11,0,0,8,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2e52942108162108)] ?_
  decide +kernel

theorem step61329 : Forces 17 181 14 [1,3,9,0,0,6,10,0,11,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step77918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77919⟩, step77920⟩, True.intro⟩, True.intro⟩, step77921⟩, True.intro⟩, step77922⟩, step77923⟩, True.intro⟩, step77924⟩, step77925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38651 : Forces 17 181 13 [1,3,9,0,0,6,10,0,11,0,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61329
  decide +kernel

theorem step19691 : Forces 17 181 12 [1,3,9,0,0,6,10,0,11,0,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38651
  decide +kernel

theorem step77926 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,11,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step77927 : Forces 17 181 15 [1,3,9,14,0,6,10,0,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step77928 : Forces 17 181 15 [1,3,9,0,14,6,10,0,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x86141ac426ad46d9290714830941478e41872083902),(588,p 0x84d6b45ad64c84202108),(1177,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step77929 : Forces 17 181 15 [1,3,9,0,0,6,10,14,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(161,p 0x86141ac4272d46cc4a05a4e29262688e41872083902),(430,p 0x86141ac3a6ad464b4a0524e29262278c41862083102),(215,p 0x2174d6b0c96b51525281a48841842082102),(269,p 0x85b35ac325ad45494a06922106),(269,p 0x216cd6b062d625291a2108),(1129,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step97611 : Forces 17 181 16 [1,3,9,0,0,6,10,0,14,11,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97612 : Forces 17 181 16 [1,3,9,15,0,6,10,0,14,11,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97613 : Forces 17 181 16 [1,3,9,0,15,6,10,0,14,11,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step97614 : Forces 17 181 16 [1,3,9,0,0,6,10,15,14,11,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step97615 : Forces 17 181 16 [1,3,9,0,0,6,10,0,14,11,15,8,0,0,5,2] [] Required := by
  refine priced 9996 [(533,p 0x430a0d6106ac835435a932620e2d062678e41872083902),(267,p 0x85b35ac26420e21061a48841842082102),(400,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step97616 : Forces 17 181 16 [1,3,9,0,0,6,10,0,14,11,0,8,15,0,5,2] [] Required := by
  refine priced 10003 [(449,p 0x42839a41cc4272d43569325a0e29062678e41872083902),(113,p 0x42839a41cc3e6ad431692e520e29062278c41862083102),(225,p 0x42839a41cc3662d42d692a4a0e25061e58841842082102),(224,p 0x39ce16b5884202108),(674,p 0xe7384210)] ?_
  decide +kernel

theorem step97617 : Forces 17 181 16 [1,3,9,0,0,6,10,0,14,11,0,8,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step77930 : Forces 17 181 15 [1,3,9,0,0,6,10,0,14,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97612⟩, step97613⟩, True.intro⟩, True.intro⟩, step97614⟩, True.intro⟩, True.intro⟩, step97615⟩, True.intro⟩, step97616⟩, step97617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77931 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,11,14,8,0,0,5,2] [] Required := by
  refine priced 10003 [(460,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(345,p 0x2174d6b0aa6420e21061a48841842082102),(229,p 0x42d9ad61544841c6922106),(230,p 0x42d9ad61521081a2108),(115,p 0x42d9ad6152108162108)] ?_
  decide +kernel

theorem step77932 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,11,0,8,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x85073483987cd5a8cae520e29062278c41862083102),(1539,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step77933 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,11,0,8,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step61330 : Forces 17 181 14 [1,3,9,0,0,6,10,0,0,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step77926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77927⟩, step77928⟩, True.intro⟩, True.intro⟩, step77929⟩, step77930⟩, True.intro⟩, step77931⟩, True.intro⟩, step77932⟩, step77933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38652 : Forces 17 181 13 [1,3,9,0,0,6,10,0,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61330
  decide +kernel

theorem step19692 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38652
  decide +kernel

theorem step19693 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,0,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(133,p 0x10c2835841ab42db2620e2d062688e41872083902),(267,p 0x10c2835841ab36cb25a0e29062678c41862083102),(267,p 0x10c2835841ab36cae5a0e29062278c41862083102),(400,p 0x426b5a5532108162108),(400,p 0xe9ad6954c84202108)] ?_
  decide +kernel

theorem step19694 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,0,0,8,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0e690730eb6cae520e25062278c41852082902),(1,p 0x39ce2eaa64210)] ?_
  decide +kernel

theorem step19695 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,0,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 13 15 16 ?_
  decide +kernel

theorem step8206 : Forces 17 181 11 [1,3,9,0,0,6,10,0,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19688⟩, step19689⟩, True.intro⟩, True.intro⟩, step19690⟩, step19691⟩, step19692⟩, step19693⟩, True.intro⟩, step19694⟩, step19695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19696 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98941728e62678c41862083102),(4,p 0x218506b10b6c96941728e62278c41862083102),(12,p 0x218506b0eb6c96941524e62278c41852082902),(8,p 0x2184d6b0cb2b94941320e61e58841842082102),(4,p 0x2135ad32b9494911ce61a2108),(2,p 0x84d6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step19697 : Forces 17 181 12 [1,3,9,11,0,6,0,10,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b64b4a0a9273111ca40c51852882942),(769,p 0x85b35ac32baa4a50447398314a)] ?_
  decide +kernel

theorem step19698 : Forces 17 181 12 [1,3,9,0,11,6,0,10,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(571,p 0x10c2835885b64c4a0b94730939478c41862083102),(176,p 0x10c2835875b64a4a0a92730839478c41862083102),(264,p 0x84d6b4baa4a523c73982108),(22,p 0x2135ad2ea92948739c2108),(132,p 0xf9ad6975494a439ce),(132,p 0xf9ad68a52839ce)] ?_
  decide +kernel

theorem step19699 : Forces 17 181 12 [1,3,9,0,0,6,11,10,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x10c2835885d6cc4a05a4e29262688e41872083902),(322,p 0x10c283586d95ca4a04a4e25262268a41842082102),(161,p 0x42d9ad6195d525281a48841842082102),(807,p 0x10b66b586575494a06922106),(322,p 0xd6b45294)] ?_
  decide +kernel

theorem step19700 : Forces 17 181 12 [1,3,9,0,0,6,0,10,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(242,p 0x10c2835885b314918a41728e62678c41862083102),(303,p 0x10c2835885b314918a41528e62678c41862083102),(91,p 0x10c2835875b314918a41528e62268c41862083102),(61,p 0x10c283586d9294914a41324e61e58841842082102),(333,p 0x10ba6b58657294914a41120e61a48841842082102),(182,p 0x85b35ac32a94a4911ce61a2108),(121,p 0xe7385294)] ?_
  decide +kernel

theorem step77934 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step77935 : Forces 17 181 15 [1,3,9,14,0,6,0,10,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step77936 : Forces 17 181 15 [1,3,9,0,14,6,0,10,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(196,p 0x86141ac426ad464c4a0b94730939478c41862083102),(196,p 0x86141ac3a6ad464b4a0a94730839478c41862083102),(392,p 0x86141ac3a6ad464b4a0a94730839468c41862083102),(196,p 0x426b5a64b5a852524473982108),(393,p 0x1f35ad16b5894a439ce),(392,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step97618 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step97619 : Forces 17 181 16 [1,3,9,15,0,6,14,10,0,11,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step97620 : Forces 17 181 16 [1,3,9,0,15,6,14,10,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x218506b0e9ab5192d2814938a49878c41862083102),(715,p 0x85b35ac325ad45494a02108),(714,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97621 : Forces 17 181 16 [1,3,9,0,0,6,14,10,15,11,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(83,p 0x10c283586cd5a862d231682278c41862083102),(743,p 0x10c283586cd5a862d22d682268c41852082902),(248,p 0x42e9ad619316a1a48841842082102),(496,p 0x42d9ad6192d6a1a2108)] ?_
  decide +kernel

theorem step97622 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,15,8,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0d6106ac6b5464c4a0524e29262278c41862083102),(666,p 0x10b66b585494a06922106)] ?_
  decide +kernel

theorem step122880 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,0,8,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step122881 : Forces 17 181 17 [1,3,9,16,0,6,14,10,0,11,0,8,15,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x2141cd20e61b356a32525029271493111ca40c51862883142),(1177,p 0x2139cd325ad45494a0314a)] ?_
  decide +kernel

theorem step122882 : Forces 17 181 17 [1,3,9,0,16,6,14,10,0,11,0,8,15,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(715,p 0x41ce325ad45494a02108),(714,p 0xe7385ad6)] ?_
  decide +kernel

theorem step122883 : Forces 17 181 17 [1,3,9,0,0,6,14,10,16,11,0,8,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839874d5a862d22d682268c41852082902)] ?_
  decide +kernel

theorem step122884 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,16,8,15,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step122885 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,0,8,15,16,5,2] [] Required := by
  refine collision 11 13 13 16 23 ?_
  decide +kernel

theorem step97623 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step122880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122881⟩, step122882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122883⟩, True.intro⟩, step122884⟩, True.intro⟩, True.intro⟩, step122885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97624 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,8,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77937 : Forces 17 181 15 [1,3,9,0,0,6,14,10,0,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97619⟩, step97620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97621⟩, True.intro⟩, step97622⟩, True.intro⟩, step97623⟩, step97624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77938 : Forces 17 181 15 [1,3,9,0,0,6,0,10,14,11,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(715,p 0x85d35ac325ad44483986922106)] ?_
  decide +kernel

theorem step77939 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,14,8,0,0,5,2] [] Required := by
  refine priced 137 [(1,p 0x86141ac20d5906a8d9894192ce62a88e41872083902),(5,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(3,p 0x86141ac1ed58d6a8c98941528e62278c41862083102),(3,p 0x2174d6b0a92941120e61a48841842082102),(1,p 0x216cd6b0a9294111ce61a2108),(3,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step77940 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,8,14,0,5,2] [] Required := by
  refine priced 9999 [(130,p 0x850734839884d5a8c98941528e62678c41862083102),(162,p 0x850734839884d5a8c98941528e62278c41862083102),(98,p 0x850734839884d5a8c98941528e62268c41862083102),(129,p 0x850734839884d5a8c96941528e62268c41862083102),(163,p 0x850734839874d5a8c96941528e62268c41862083102),(97,p 0x850734839874d5a8c96941528e62268a41852082902),(130,p 0x85073483986cc5a8b94941324e61e58841842082102)] ?_
  decide +kernel

theorem step97625 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,0,8,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step97626 : Forces 17 181 16 [1,3,9,15,0,6,0,10,0,11,0,8,0,14,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2141ac366ad464b4a0a9473111ca40c51862883142),(263,p 0x426b5864c5a8a94941120e61a2948),(527,p 0x426b5864c5a8a92941120e61a2948),(263,p 0x3a6b5864b5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step97627 : Forces 17 181 16 [1,3,9,0,15,6,0,10,0,11,0,8,0,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step97628 : Forces 17 181 16 [1,3,9,0,0,6,15,10,0,11,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step122886 : Forces 17 181 17 [1,3,9,0,0,6,0,10,15,11,0,8,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e62678c41862083102),(4,p 0x2141ac426ad4316916b41728e62278c41862083102),(12,p 0x2141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x109ad619316a16b49320e61e58841842082102),(4,p 0xd6b4c96b5111ce61a2108),(2,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step122887 : Forces 17 181 17 [1,3,9,16,0,6,0,10,15,11,0,8,0,14,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step122888 : Forces 17 181 17 [1,3,9,0,16,6,0,10,15,11,0,8,0,14,5,2] [] Required := by
  refine priced 9998 [(385,p 0x10a0d621356a18b48c5a0b94730939478c41862083102),(384,p 0x10a0d61f356a18b48c5a0a94730939478c41862083102),(385,p 0xd6b439ce)] ?_
  decide +kernel

theorem step122889 : Forces 17 181 17 [1,3,9,0,0,6,16,10,15,11,0,8,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step122890 : Forces 17 181 17 [1,3,9,0,0,6,0,10,15,11,16,8,0,14,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835841ab1ad51528e62278c41862083102),(1,p 0x4283583dab1ad51528e62268c41862083102),(4,p 0x366b584473986922106)] ?_
  decide +kernel

theorem step122891 : Forces 17 181 17 [1,3,9,0,0,6,0,10,15,11,0,8,16,14,5,2] [] Required := by
  refine priced 13 [(1,p 0x426ad4316918b41528e62278c41862083102)] ?_
  decide +kernel

theorem step97629 : Forces 17 181 16 [1,3,9,0,0,6,0,10,15,11,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step122886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122887⟩, step122888⟩, True.intro⟩, step122889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122890⟩, True.intro⟩, step122891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97630 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,15,8,0,14,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac20d58d6a8c98941528e62278c41862083102),(666,p 0x1b35ac2a4a504483986922106)] ?_
  decide +kernel

theorem step97631 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,0,8,15,14,5,2] [] Required := by
  refine priced 10002 [(389,p 0x84d5a8c96941528e62268c41862083102),(278,p 0x74d5a8c96941528e62268c41862083102),(222,p 0x64c5a8a94941120e61e58841842082102),(111,p 0x64b5a8a94941120e61a48841842082102),(444,p 0x64b5a8a92941120e61a2108)] ?_
  decide +kernel

theorem step77941 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step97625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97626⟩, step97627⟩, True.intro⟩, step97628⟩, True.intro⟩, step97629⟩, True.intro⟩, step97630⟩, True.intro⟩, step97631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61331 : Forces 17 181 14 [1,3,9,0,0,6,0,10,0,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step77934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77935⟩, step77936⟩, True.intro⟩, step77937⟩, True.intro⟩, step77938⟩, True.intro⟩, step77939⟩, True.intro⟩, step77940⟩, step77941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38653 : Forces 17 181 13 [1,3,9,0,0,6,0,10,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61331
  decide +kernel

theorem step19701 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38653
  decide +kernel

theorem step19702 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10c2835841ab36c98941728e62278c41862083102),(370,p 0x84d6b4a9294911ce6162108)] ?_
  decide +kernel

theorem step19703 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,8,11,0,5,2] [] Required := by
  refine priced 9997 [(61,p 0x10a0e6907310b6d98941728e62678c41862083102),(184,p 0x10a0e6907310b6c98941728e62678c41862083102),(62,p 0x10a0e6907310b6c98941528e62278c41862083102),(245,p 0x10a0e6907310b6c96941528e62278c41862083102),(61,p 0x10a0e690730eb6c96941528e62278c41862083102),(123,p 0x10a0e690730db6b94941524e62268a41842082102),(62,p 0x10a0e690730db6b94941524e61e68841842082102),(122,p 0x10a0e690730db6b94941324e61e68841842082102),(62,p 0xa92948739c2108),(245,p 0xa52839ce)] ?_
  decide +kernel

theorem step19704 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step8207 : Forces 17 181 11 [1,3,9,0,0,6,0,10,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19697⟩, step19698⟩, True.intro⟩, step19699⟩, True.intro⟩, step19700⟩, step19701⟩, step19702⟩, True.intro⟩, step19703⟩, step19704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19705 : Forces 17 181 12 [1,3,9,0,0,6,0,0,10,0,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6629265728e62678c41862083102),(4,p 0x218506b10b662925d728e62278c41862083102),(12,p 0x218506b0eb662925d524e62278c41852082902),(8,p 0x2184d6b0cb25a9255320e61e58841842082102),(4,p 0x84d6b4cae52924511ce61a2108),(2,p 0x84d6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step19706 : Forces 17 181 12 [1,3,9,11,0,6,0,0,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b31492ea9273111ca40c51852882942),(769,p 0x85b35ac32b94a493447398314a)] ?_
  decide +kernel

theorem step19707 : Forces 17 181 12 [1,3,9,0,11,6,0,0,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(212,p 0x10c2835885b354932b94730939478e41862083102),(170,p 0x10c2835885b314932b94730939478c41862083102),(212,p 0x10c2835885b31492ea94730939478c41862083102),(128,p 0x10c2835875b31492ea94730939478c41862083102),(42,p 0x85b35ac32b94a4914473982108),(85,p 0x85b35ac2ea94a4913c73982108),(43,p 0x2135ad2ea94a4913c73982108),(233,p 0x2135ad2e529444739c2108),(128,p 0x109ad697294a2239ce)] ?_
  decide +kernel

theorem step77942 : Forces 17 181 15 [1,3,9,0,0,6,11,0,10,0,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step77943 : Forces 17 181 15 [1,3,9,14,0,6,11,0,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step77944 : Forces 17 181 15 [1,3,9,0,14,6,11,0,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x86141ac42d9aa497290714830941478e41872083902),(435,p 0x86141ac3ad98a497290714830941478e41862083102),(435,p 0x84d6b4b94a5084202108),(1739,p 0x3a6b5a5ca5284210)] ?_
  decide +kernel

theorem step77945 : Forces 17 181 15 [1,3,9,0,0,6,11,14,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(325,p 0x86141ac42d9aa48c5205a8e29462678c41862083102),(238,p 0x86141ac3ad98a48b520528e29462678c41862083102),(86,p 0x2184e6b0db25a9229481e58841842082102),(455,p 0x10ba6b5865729491a48841842082102),(433,p 0x10b66b5865529491a2108)] ?_
  decide +kernel

theorem step97632 : Forces 17 181 16 [1,3,9,0,0,6,11,0,10,14,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97633 : Forces 17 181 16 [1,3,9,15,0,6,11,0,10,14,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step97634 : Forces 17 181 16 [1,3,9,0,15,6,11,0,10,14,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step97635 : Forces 17 181 16 [1,3,9,0,0,6,11,15,10,14,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(360,p 0x218506b109ab50d5a462d02d672678e41862083102),(188,p 0x10c2835874d5a862d22d682278c41862083102),(86,p 0x8613dac3662d42d691e58841842082102),(393,p 0x42e9ad6192d6a1a48841842082102),(514,p 0x10b66b58316b1a2108)] ?_
  decide +kernel

theorem step97636 : Forces 17 181 16 [1,3,9,0,0,6,11,0,10,14,15,8,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106ac6b5435a9325a0e29062678e41862083102),(1,p 0x426b5a2108162108),(1,p 0xe9ad6884202108)] ?_
  decide +kernel

theorem step97637 : Forces 17 181 16 [1,3,9,0,0,6,11,0,10,14,0,8,15,0,5,2] [] Required := by
  refine priced 51 [(2,p 0x42839a41cc426ad4356932520e29062678c41862083102),(1,p 0x42839a41cc3a6ad431692e520e29062278c41862083102),(1,p 0x42839a41cc3662d431692a4a0e25061e68a41842082102),(1,p 0x42839a3dcc3662d42d692a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step97638 : Forces 17 181 16 [1,3,9,0,0,6,11,0,10,14,0,8,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step77946 : Forces 17 181 15 [1,3,9,0,0,6,11,0,10,14,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97633⟩, step97634⟩, True.intro⟩, True.intro⟩, step97635⟩, True.intro⟩, True.intro⟩, step97636⟩, True.intro⟩, step97637⟩, step97638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77947 : Forces 17 181 15 [1,3,9,0,0,6,11,0,10,0,14,8,0,0,5,2] [] Required := by
  refine priced 10001 [(597,p 0x86141ac20d59b3549325a0e29062678e41862083102),(299,p 0x2174d6b0b94a49321071a48841842082102),(447,p 0x84d6b452942108162108),(299,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step77948 : Forces 17 181 15 [1,3,9,0,0,6,11,0,10,0,0,8,14,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x850734839885b35492e520e29062678c41862083102),(1,p 0x85073483987db31492e520e29062278c41862083102),(2,p 0x85073473986d92d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step77949 : Forces 17 181 15 [1,3,9,0,0,6,11,0,10,0,0,8,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2e52942108162108)] ?_
  decide +kernel

theorem step61332 : Forces 17 181 14 [1,3,9,0,0,6,11,0,10,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step77942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77943⟩, step77944⟩, True.intro⟩, True.intro⟩, step77945⟩, True.intro⟩, step77946⟩, step77947⟩, True.intro⟩, step77948⟩, step77949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38654 : Forces 17 181 13 [1,3,9,0,0,6,11,0,10,0,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61332
  decide +kernel

theorem step19708 : Forces 17 181 12 [1,3,9,0,0,6,11,0,10,0,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38654
  decide +kernel

theorem step19709 : Forces 17 181 12 [1,3,9,0,0,6,0,11,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(242,p 0x10c2835885b314918a41728e62678c41862083102),(303,p 0x10c2835885b314918a41528e62678c41862083102),(91,p 0x10c2835875b314918a41528e62268c41862083102),(61,p 0x10c283586d9294914a41324e61e58841842082102),(333,p 0x10ba6b58657294914a41120e61a48841842082102),(182,p 0x85b35ac32a94a4911ce61a2108),(121,p 0xe7385294)] ?_
  decide +kernel

theorem step77950 : Forces 17 181 15 [1,3,9,0,0,6,0,0,10,11,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step77951 : Forces 17 181 15 [1,3,9,14,0,6,0,0,10,11,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step77952 : Forces 17 181 15 [1,3,9,0,14,6,0,0,10,11,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x86141ac3a6ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea92730839468c41862083102),(731,p 0x216cd6b0c96b5113c73982108),(976,p 0x3a6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step97639 : Forces 17 181 16 [1,3,9,0,0,6,14,0,10,11,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step97640 : Forces 17 181 16 [1,3,9,15,0,6,14,0,10,11,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97641 : Forces 17 181 16 [1,3,9,0,15,6,14,0,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step122892 : Forces 17 181 17 [1,3,9,0,0,6,14,15,10,11,0,8,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step122893 : Forces 17 181 17 [1,3,9,16,0,6,14,15,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step122894 : Forces 17 181 17 [1,3,9,0,16,6,14,15,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step122895 : Forces 17 181 17 [1,3,9,0,0,6,14,15,10,11,16,8,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step122896 : Forces 17 181 17 [1,3,9,0,0,6,14,15,10,11,0,8,16,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839874d5a862d22d682268c41852082902)] ?_
  decide +kernel

theorem step122897 : Forces 17 181 17 [1,3,9,0,0,6,14,15,10,11,0,8,0,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step97642 : Forces 17 181 16 [1,3,9,0,0,6,14,15,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step122892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122893⟩, step122894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122895⟩, True.intro⟩, step122896⟩, step122897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97643 : Forces 17 181 16 [1,3,9,0,0,6,14,0,10,11,15,8,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x430a0d6106ac735435a9325a0e29062678e41862083102),(294,p 0x430a0d6106ac6b5435a9325a0e29062278c41862083102),(294,p 0x42d9ad61321071a48841842082102),(294,p 0x10b66b584c841c6922106),(295,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step97644 : Forces 17 181 16 [1,3,9,0,0,6,14,0,10,11,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(195,p 0x42839a41cc4272d43569325a0e29062678c41862083102),(293,p 0x42839a41cc3a6ad435692e520e29062278c41862083102),(195,p 0x42839a41cc366ad431692e520e29062268c41852082902),(195,p 0x42839a41cc366ad431692a520e25061e68a41842082102),(342,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step97645 : Forces 17 181 16 [1,3,9,0,0,6,14,0,10,11,0,8,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77953 : Forces 17 181 15 [1,3,9,0,0,6,14,0,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step97639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97640⟩, step97641⟩, True.intro⟩, True.intro⟩, step97642⟩, True.intro⟩, True.intro⟩, step97643⟩, True.intro⟩, step97644⟩, step97645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77954 : Forces 17 181 15 [1,3,9,0,0,6,0,14,10,11,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(145,p 0x86141ac426ad4356918b41728e62678c41862083102),(580,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(145,p 0x430a0d61b316a18b49524e61e68841842082102),(144,p 0x85b35ac325ad44473986922106),(725,p 0xe73839ce)] ?_
  decide +kernel

theorem step77955 : Forces 17 181 15 [1,3,9,0,0,6,0,0,10,11,14,8,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(666,p 0x109ad6933c73986922106)] ?_
  decide +kernel

theorem step77956 : Forces 17 181 15 [1,3,9,0,0,6,0,0,10,11,0,8,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x850734839884e5a86ad265528e62278c41862083102),(1,p 0x850734839874d5a862d25d528e62268c41862083102),(2,p 0x39ce2239ce)] ?_
  decide +kernel

theorem step77957 : Forces 17 181 15 [1,3,9,0,0,6,0,0,10,11,0,8,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step61333 : Forces 17 181 14 [1,3,9,0,0,6,0,0,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step77950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77951⟩, step77952⟩, True.intro⟩, step77953⟩, step77954⟩, True.intro⟩, True.intro⟩, step77955⟩, True.intro⟩, step77956⟩, step77957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38655 : Forces 17 181 13 [1,3,9,0,0,6,0,0,10,11,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61333
  decide +kernel

theorem step19710 : Forces 17 181 12 [1,3,9,0,0,6,0,0,10,11,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38655
  decide +kernel

theorem step19711 : Forces 17 181 12 [1,3,9,0,0,6,0,0,10,0,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10c2835841ab366a9265728e62678e41862083102),(351,p 0x10c2835841ab36629265728e62278c41862083102),(175,p 0x84d6b4529444f1ce6162108),(176,p 0x2135ad14a5113c73982108),(175,p 0x84d6b4529444739c2108)] ?_
  decide +kernel

theorem step19712 : Forces 17 181 12 [1,3,9,0,0,6,0,0,10,0,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(74,p 0x10a0e6907310ba6a9265728e62678c41862083102),(49,p 0x10a0e6907310ba6a9265528e62678c41862083102),(74,p 0x10a0e6907310b66a9265528e62678c41862083102),(99,p 0x10a0e690730eb66a9265528e62278c41862083102),(73,p 0x10a0e690730eb6629265528e62278c41862083102),(370,p 0x10a0e690730eb662925d524e62278c41852082902),(222,p 0x10a0e690730db25a9255324e61e58841842082102),(24,p 0x84e734baa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step19713 : Forces 17 181 12 [1,3,9,0,0,6,0,0,10,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step8208 : Forces 17 181 11 [1,3,9,0,0,6,0,0,10,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19706⟩, step19707⟩, True.intro⟩, step19708⟩, step19709⟩, True.intro⟩, step19710⟩, step19711⟩, True.intro⟩, step19712⟩, step19713⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
