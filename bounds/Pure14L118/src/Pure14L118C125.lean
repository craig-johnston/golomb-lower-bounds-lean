import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6361 : Forces 14 118 9 [1,0,6,0,0,0,4,0,0,7,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25661 : Forces 14 118 11 [1,8,6,0,0,0,4,0,0,7,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step25662 : Forces 14 118 11 [1,8,6,10,0,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step47545 : Forces 14 118 12 [1,8,6,0,10,0,4,0,0,7,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47546 : Forces 14 118 12 [1,8,6,11,10,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step47547 : Forces 14 118 12 [1,8,6,0,10,11,4,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47548 : Forces 14 118 12 [1,8,6,0,10,0,4,11,0,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47549 : Forces 14 118 12 [1,8,6,0,10,0,4,0,11,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step47550 : Forces 14 118 12 [1,8,6,0,10,0,4,0,0,7,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdaa520e4c831478a41852082902),(357,p 0xaa64a0e44731458841842082102),(358,p 0x2a99283911cc5162106)] ?_
  decide +kernel

theorem step25663 : Forces 14 118 11 [1,8,6,0,10,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step47545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47546⟩, True.intro⟩, step47547⟩, True.intro⟩, step47548⟩, step47549⟩, True.intro⟩, step47550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25664 : Forces 14 118 11 [1,8,6,0,0,10,4,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25665 : Forces 14 118 11 [1,8,6,0,0,0,4,10,0,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step25666 : Forces 14 118 11 [1,8,6,0,0,0,4,0,10,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step25667 : Forces 14 118 11 [1,8,6,0,0,0,4,0,0,7,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13430 : Forces 14 118 10 [1,8,6,0,0,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step25661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25662⟩, step25663⟩, step25664⟩, True.intro⟩, step25665⟩, step25666⟩, True.intro⟩, step25667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6362 : Forces 14 118 9 [1,8,6,0,0,0,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13430
  decide +kernel

theorem step6363 : Forces 14 118 9 [1,0,6,8,0,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394818a3162882),(1,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step6364 : Forces 14 118 9 [1,0,6,0,8,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6365 : Forces 14 118 9 [1,0,6,0,0,8,4,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6366 : Forces 14 118 9 [1,0,6,0,0,0,4,8,0,7,0,2,3] [] Required := by
  refine priced 10003 [(149,p 0xd9ab51729281493954511c83162882),(299,p 0xd9ab517292814939144d1483122082),(597,p 0xd9ab517292814939144b1483122082),(149,p 0xd9ab515292814939144b1483122082),(299,p 0xd9ab51529281293913cb1083122082),(298,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6367 : Forces 14 118 9 [1,0,6,0,0,0,4,0,8,7,0,2,3] [] Required := by
  refine priced 10000 [(181,p 0xd9ab50d5a4b94839544f1883162882),(602,p 0xd9ab50d5a4b94839344f1883162882),(181,p 0xd9ab50d5a4a94839344b1483122082),(60,p 0xd9ab50d5a4a9283913cb1083122082)] ?_
  decide +kernel

theorem step6368 : Forces 14 118 9 [1,0,6,0,0,0,4,0,0,7,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f1883162882),(2,p 0x2aa9283913cd1083122082),(2,p 0x9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2755 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step6361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6362⟩, True.intro⟩, step6363⟩, step6364⟩, step6365⟩, True.intro⟩, step6366⟩, step6367⟩, True.intro⟩, step6368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2756 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(238,p 0xdb6a94839344f1483162882),(238,p 0xdb6a94839344f1483122082),(476,p 0xdae99283913cd1483122082),(477,p 0xdaa992838f3cb10830e1882),(476,p 0x9a2420e34b10840a1082),(476,p 0x26421034b10840a1082)] ?_
  decide +kernel

theorem step2757 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b9483934472906962882),(2,p 0x36daaa9283913c62904922082),(2,p 0xdaa9a6420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13431 : Forces 14 118 10 [1,7,0,6,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13432 : Forces 14 118 10 [1,7,9,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step13433 : Forces 14 118 10 [1,7,0,6,9,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(860,p 0xdb6daa520e4c831439882c518828c2),(108,p 0xdb6aa64a0e44831439882c418820c2),(107,p 0xdb6aa64a0e44731431882c418820c2),(215,p 0x6d54d321071e318a1c318818c2),(108,p 0x36aa6890838631818c6)] ?_
  decide +kernel

theorem step13434 : Forces 14 118 10 [1,7,0,6,0,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xdb6daa4a0e250622394834518828c2),(317,p 0xdb6caa4a0e25062239482c418820c2),(159,p 0xdb6caa4a0e25061e39482c418820c2),(317,p 0xdb6aaa4a0e25061e39482c418820c2),(477,p 0xdb6aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25668 : Forces 14 118 11 [1,7,0,6,0,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step25669 : Forces 14 118 11 [1,7,10,6,0,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step25670 : Forces 14 118 11 [1,7,0,6,10,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step25671 : Forces 14 118 11 [1,7,0,6,0,10,4,9,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step47551 : Forces 14 118 12 [1,7,0,6,0,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47552 : Forces 14 118 12 [1,7,11,6,0,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step47553 : Forces 14 118 12 [1,7,0,6,11,0,4,9,10,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x36d9aa48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step47554 : Forces 14 118 12 [1,7,0,6,0,11,4,9,10,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47555 : Forces 14 118 12 [1,7,0,6,0,0,4,9,10,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47556 : Forces 14 118 12 [1,7,0,6,0,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25672 : Forces 14 118 11 [1,7,0,6,0,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47552⟩, True.intro⟩, step47553⟩, step47554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47555⟩, step47556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25673 : Forces 14 118 11 [1,7,0,6,0,0,4,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step25674 : Forces 14 118 11 [1,7,0,6,0,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step13435 : Forces 14 118 10 [1,7,0,6,0,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25669⟩, True.intro⟩, step25670⟩, step25671⟩, True.intro⟩, True.intro⟩, step25672⟩, step25673⟩, step25674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25675 : Forces 14 118 11 [1,7,0,6,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25676 : Forces 14 118 11 [1,7,10,6,0,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step25677 : Forces 14 118 11 [1,7,0,6,10,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step25678 : Forces 14 118 11 [1,7,0,6,0,10,4,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x6db31492a4a0e25061e39482c418820c2),(715,p 0x6db29492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47557 : Forces 14 118 12 [1,7,0,6,0,0,4,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47558 : Forces 14 118 12 [1,7,11,6,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step47559 : Forces 14 118 12 [1,7,0,6,11,0,4,10,9,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x36d9aa48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step47560 : Forces 14 118 12 [1,7,0,6,0,11,4,10,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47561 : Forces 14 118 12 [1,7,0,6,0,0,4,10,9,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47562 : Forces 14 118 12 [1,7,0,6,0,0,4,10,9,0,11,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b354914a40a51c9a239482c518828c2),(454,p 0x1b354914a40a51c9a239482c518820c2),(455,p 0xa528796294824318818c2),(454,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step25679 : Forces 14 118 11 [1,7,0,6,0,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47558⟩, True.intro⟩, step47559⟩, step47560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47561⟩, step47562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25680 : Forces 14 118 11 [1,7,0,6,0,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step47563 : Forces 14 118 12 [1,7,0,6,0,0,4,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step47564 : Forces 14 118 12 [1,7,11,6,0,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step47565 : Forces 14 118 12 [1,7,0,6,11,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492a520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step47566 : Forces 14 118 12 [1,7,0,6,0,11,4,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47567 : Forces 14 118 12 [1,7,0,6,0,0,4,11,9,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47568 : Forces 14 118 12 [1,7,0,6,0,0,4,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25681 : Forces 14 118 11 [1,7,0,6,0,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step47563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47564⟩, True.intro⟩, step47565⟩, step47566⟩, True.intro⟩, step47567⟩, True.intro⟩, step47568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13436 : Forces 14 118 10 [1,7,0,6,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25676⟩, True.intro⟩, step25677⟩, step25678⟩, True.intro⟩, step25679⟩, True.intro⟩, step25680⟩, step25681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13437 : Forces 14 118 10 [1,7,0,6,0,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step13438 : Forces 14 118 10 [1,7,0,6,0,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(667,p 0x6db54a41c9a239482c518828c2),(666,p 0x6d54c941c89e314824418820c2),(667,p 0x264210)] ?_
  decide +kernel

theorem step6369 : Forces 14 118 9 [1,7,0,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13432⟩, True.intro⟩, step13433⟩, step13434⟩, True.intro⟩, step13435⟩, step13436⟩, step13437⟩, step13438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2758 : Forces 14 118 8 [1,7,0,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6369
  decide +kernel

theorem step2759 : Forces 14 118 8 [1,0,7,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db5ca41c9a2394818a3162882),(288,p 0x1b6d554941c89e314814a3122082),(385,p 0xdb6aaa4a0e44f18a4122082),(288,p 0xdaaaa6420e3cd14a4122082),(96,p 0x36aa6990838f18a50e1882)] ?_
  decide +kernel

theorem step2760 : Forces 14 118 8 [1,0,0,6,7,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db6ca41c992628831079a3082),(233,p 0x1b6db5ca41c99062883106962882),(407,p 0x1b6db5ca41c99062873106962882),(73,p 0x1b6db54941c89062873106962882),(160,p 0x1b6d754941c89062873105962882),(73,p 0x1b6d754941c88e62873105962882),(102,p 0x36aa6990838631848a1082),(58,p 0xd5ac9a2420e18c60a1082),(102,p 0x356b26421018c60a1082)] ?_
  decide +kernel

theorem step2761 : Forces 14 118 8 [1,0,0,6,0,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b6db5ca41c4a0c4472906962882),(454,p 0x1b6d554941c4a0c3c72904922082),(455,p 0x1b6d54c941c420c3c62904922082)] ?_
  decide +kernel

theorem step2762 : Forces 14 118 8 [1,0,0,6,0,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(571,p 0x1b6db2d281493934482905962882),(286,p 0x1b6d529281293913c62905922082),(286,p 0x1b6d529281293913c62904922082),(286,p 0x1b55325281293912c529048e1882)] ?_
  decide +kernel

theorem step2763 : Forces 14 118 8 [1,0,0,6,0,0,4,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(74,p 0x1b6cd524a9483934472906962882),(519,p 0x1b6cd524a9483934472905962882),(444,p 0x1b6cc524a9283933c72905922082),(148,p 0x1b54a52499283913452904922082),(74,p 0x6ca528992838f2c529048e1882),(74,p 0x6ca528992838f2c529048a1082),(74,p 0x6ca528990838f2c529048a1082)] ?_
  decide +kernel

theorem step2764 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step2765 : Forces 14 118 8 [1,0,0,6,0,0,4,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(238,p 0xdb6a9483934472905962882),(238,p 0xdb6a9483934472905922082),(476,p 0xdae99283913c62905922082),(477,p 0xdaa992838f3c529048e1882),(476,p 0x9a2420e34529438a1082),(476,p 0x26421034529438a1082)] ?_
  decide +kernel

theorem step1413 : Forces 14 118 7 [1,0,0,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2758⟩, step2759⟩, True.intro⟩, step2760⟩, step2761⟩, True.intro⟩, step2762⟩, step2763⟩, step2764⟩, step2765⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
