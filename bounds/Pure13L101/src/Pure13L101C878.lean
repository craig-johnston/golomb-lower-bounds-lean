import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32553 : Forces 13 101 9 [1,3,0,0,6,7,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step32554 : Forces 13 101 9 [1,3,8,0,6,7,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step32555 : Forces 13 101 9 [1,3,0,8,6,7,5,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step32556 : Forces 13 101 9 [1,3,0,0,6,7,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step69585 : Forces 13 101 10 [1,3,0,0,6,7,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69586 : Forces 13 101 10 [1,3,9,0,6,7,5,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69587 : Forces 13 101 10 [1,3,0,9,6,7,5,0,8,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69588 : Forces 13 101 10 [1,3,0,0,6,7,5,9,8,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step126779 : Forces 13 101 11 [1,3,0,0,6,7,5,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126780 : Forces 13 101 11 [1,3,10,0,6,7,5,0,8,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126781 : Forces 13 101 11 [1,3,0,10,6,7,5,0,8,9,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step126782 : Forces 13 101 11 [1,3,0,0,6,7,5,10,8,9,0,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step126783 : Forces 13 101 11 [1,3,0,0,6,7,5,0,8,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69589 : Forces 13 101 10 [1,3,0,0,6,7,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step126779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126780⟩, step126781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126782⟩, True.intro⟩, True.intro⟩, step126783⟩, True.intro⟩
  decide +kernel

theorem step126784 : Forces 13 101 11 [1,3,0,0,6,7,5,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step126785 : Forces 13 101 11 [1,3,10,0,6,7,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126786 : Forces 13 101 11 [1,3,0,10,6,7,5,0,8,0,9,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a499290714830941442083c718838c2),(666,p 0xa5284210),(2000,p 0x5294)] ?_
  decide +kernel

theorem step126787 : Forces 13 101 11 [1,3,0,0,6,7,5,10,8,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step126788 : Forces 13 101 11 [1,3,0,0,6,7,5,0,8,10,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step69590 : Forces 13 101 10 [1,3,0,0,6,7,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step126784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126785⟩, step126786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126787⟩, True.intro⟩, step126788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32557 : Forces 13 101 9 [1,3,0,0,6,7,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69586⟩, step69587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69588⟩, True.intro⟩, step69589⟩, step69590⟩, True.intro⟩
  decide +kernel

theorem step69591 : Forces 13 101 10 [1,3,0,0,6,7,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69592 : Forces 13 101 10 [1,3,9,0,6,7,5,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69593 : Forces 13 101 10 [1,3,0,9,6,7,5,0,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d4659310714830a4144a083c718838c2),(1250,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step69594 : Forces 13 101 10 [1,3,0,0,6,7,5,9,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step126789 : Forces 13 101 11 [1,3,0,0,6,7,5,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126790 : Forces 13 101 11 [1,3,10,0,6,7,5,0,9,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126791 : Forces 13 101 11 [1,3,0,10,6,7,5,0,9,8,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step126792 : Forces 13 101 11 [1,3,0,0,6,7,5,10,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126793 : Forces 13 101 11 [1,3,0,0,6,7,5,0,9,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69595 : Forces 13 101 10 [1,3,0,0,6,7,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step126789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126790⟩, step126791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126792⟩, True.intro⟩, True.intro⟩, step126793⟩, True.intro⟩
  decide +kernel

theorem step69596 : Forces 13 101 10 [1,3,0,0,6,7,5,0,0,8,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step32558 : Forces 13 101 9 [1,3,0,0,6,7,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69592⟩, step69593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69594⟩, step69595⟩, True.intro⟩, step69596⟩, True.intro⟩
  decide +kernel

theorem step69597 : Forces 13 101 10 [1,3,0,0,6,7,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step69598 : Forces 13 101 10 [1,3,9,0,6,7,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69599 : Forces 13 101 10 [1,3,0,9,6,7,5,0,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xcb29928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step69600 : Forces 13 101 10 [1,3,0,0,6,7,5,9,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201077 : Forces 13 101 12 [1,3,0,0,6,7,5,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201078 : Forces 13 101 12 [1,3,11,0,6,7,5,0,9,0,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x529444841c2908),(3334,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414736 : Forces 13 101 15 [1,3,0,11,6,7,5,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414737 : Forces 13 101 15 [1,3,14,11,6,7,5,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414738 : Forces 13 101 15 [1,3,0,11,6,7,5,14,9,0,8,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step414739 : Forces 13 101 15 [1,3,0,11,6,7,5,0,9,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step370283 : Forces 13 101 14 [1,3,0,11,6,7,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step414736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414738⟩, True.intro⟩, step414739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291374 : Forces 13 101 13 [1,3,0,11,6,7,5,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step370283
  decide +kernel

theorem step201079 : Forces 13 101 12 [1,3,0,11,6,7,5,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291374
  decide +kernel

theorem step414740 : Forces 13 101 15 [1,3,0,0,6,7,5,11,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414741 : Forces 13 101 15 [1,3,14,0,6,7,5,11,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414742 : Forces 13 101 15 [1,3,0,14,6,7,5,11,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step414743 : Forces 13 101 15 [1,3,0,0,6,7,5,11,9,14,8,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step370284 : Forces 13 101 14 [1,3,0,0,6,7,5,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step414740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414741⟩, step414742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291375 : Forces 13 101 13 [1,3,0,0,6,7,5,11,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step370284
  decide +kernel

theorem step201080 : Forces 13 101 12 [1,3,0,0,6,7,5,11,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step291375
  decide +kernel

theorem step414744 : Forces 13 101 15 [1,3,0,0,6,7,5,0,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414745 : Forces 13 101 15 [1,3,14,0,6,7,5,0,9,11,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414746 : Forces 13 101 15 [1,3,0,14,6,7,5,0,9,11,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step414747 : Forces 13 101 15 [1,3,0,0,6,7,5,14,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step370285 : Forces 13 101 14 [1,3,0,0,6,7,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step414744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414745⟩, step414746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291376 : Forces 13 101 13 [1,3,0,0,6,7,5,0,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step370285
  decide +kernel

theorem step201081 : Forces 13 101 12 [1,3,0,0,6,7,5,0,9,11,8,2] [] Required := by
  refine advance 5 7 ?_ step291376
  decide +kernel

theorem step126794 : Forces 13 101 11 [1,3,0,0,6,7,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step201077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201078⟩, step201079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201080⟩, True.intro⟩, step201081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69601 : Forces 13 101 10 [1,3,0,0,6,7,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126794
  decide +kernel

theorem step69602 : Forces 13 101 10 [1,3,0,0,6,7,5,0,0,9,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step32559 : Forces 13 101 9 [1,3,0,0,6,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69598⟩, step69599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69600⟩, step69601⟩, step69602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14526 : Forces 13 101 8 [1,3,0,0,6,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32554⟩, step32555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32556⟩, step32557⟩, step32558⟩, step32559⟩, True.intro⟩
  decide +kernel

theorem step32560 : Forces 13 101 9 [1,3,0,0,6,0,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32561 : Forces 13 101 9 [1,3,8,0,6,0,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step69603 : Forces 13 101 10 [1,3,0,8,6,0,5,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step69604 : Forces 13 101 10 [1,3,9,8,6,0,5,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step69605 : Forces 13 101 10 [1,3,0,8,6,9,5,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69606 : Forces 13 101 10 [1,3,0,8,6,0,5,7,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step126795 : Forces 13 101 11 [1,3,0,8,6,0,5,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126796 : Forces 13 101 11 [1,3,10,8,6,0,5,7,0,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126797 : Forces 13 101 11 [1,3,0,8,6,10,5,7,0,9,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step126798 : Forces 13 101 11 [1,3,0,8,6,0,5,7,10,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step126799 : Forces 13 101 11 [1,3,0,8,6,0,5,7,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69607 : Forces 13 101 10 [1,3,0,8,6,0,5,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step126795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126796⟩, True.intro⟩, True.intro⟩, step126797⟩, True.intro⟩, True.intro⟩, step126798⟩, True.intro⟩, step126799⟩, True.intro⟩
  decide +kernel

theorem step126800 : Forces 13 101 11 [1,3,0,8,6,0,5,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126801 : Forces 13 101 11 [1,3,10,8,6,0,5,7,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126802 : Forces 13 101 11 [1,3,0,8,6,10,5,7,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step126803 : Forces 13 101 11 [1,3,0,8,6,0,5,7,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step370286 : Forces 13 101 14 [1,3,0,8,6,0,5,7,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370287 : Forces 13 101 14 [1,3,13,8,6,0,5,7,0,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step370288 : Forces 13 101 14 [1,3,0,8,6,13,5,7,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step370289 : Forces 13 101 14 [1,3,0,8,6,0,5,7,13,10,9,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step291377 : Forces 13 101 13 [1,3,0,8,6,0,5,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step370286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370287⟩, True.intro⟩, True.intro⟩, step370288⟩, True.intro⟩, True.intro⟩, step370289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201082 : Forces 13 101 12 [1,3,0,8,6,0,5,7,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step291377
  decide +kernel

theorem step126804 : Forces 13 101 11 [1,3,0,8,6,0,5,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201082
  decide +kernel

theorem step69608 : Forces 13 101 10 [1,3,0,8,6,0,5,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step126800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126801⟩, True.intro⟩, True.intro⟩, step126802⟩, True.intro⟩, True.intro⟩, step126803⟩, step126804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32562 : Forces 13 101 9 [1,3,0,8,6,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step69603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69604⟩, True.intro⟩, True.intro⟩, step69605⟩, True.intro⟩, True.intro⟩, step69606⟩, step69607⟩, step69608⟩, True.intro⟩
  decide +kernel

theorem step32563 : Forces 13 101 9 [1,3,0,0,6,8,5,7,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step69609 : Forces 13 101 10 [1,3,0,0,6,0,5,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step69610 : Forces 13 101 10 [1,3,9,0,6,0,5,7,8,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step69611 : Forces 13 101 10 [1,3,0,9,6,0,5,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69612 : Forces 13 101 10 [1,3,0,0,6,9,5,7,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step69613 : Forces 13 101 10 [1,3,0,0,6,0,5,7,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126805 : Forces 13 101 11 [1,3,0,0,6,0,5,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step126806 : Forces 13 101 11 [1,3,10,0,6,0,5,7,8,0,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step126807 : Forces 13 101 11 [1,3,0,10,6,0,5,7,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step126808 : Forces 13 101 11 [1,3,0,0,6,10,5,7,8,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step126809 : Forces 13 101 11 [1,3,0,0,6,0,5,7,8,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step69614 : Forces 13 101 10 [1,3,0,0,6,0,5,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step126805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126806⟩, step126807⟩, True.intro⟩, step126808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32564 : Forces 13 101 9 [1,3,0,0,6,0,5,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step69609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69610⟩, step69611⟩, True.intro⟩, step69612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69613⟩, step69614⟩, True.intro⟩
  decide +kernel

theorem step69615 : Forces 13 101 10 [1,3,0,0,6,0,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step69616 : Forces 13 101 10 [1,3,9,0,6,0,5,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step126810 : Forces 13 101 11 [1,3,0,9,6,0,5,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126811 : Forces 13 101 11 [1,3,10,9,6,0,5,7,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step126812 : Forces 13 101 11 [1,3,0,9,6,10,5,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126813 : Forces 13 101 11 [1,3,0,9,6,0,5,7,10,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step126814 : Forces 13 101 11 [1,3,0,9,6,0,5,7,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69617 : Forces 13 101 10 [1,3,0,9,6,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step126810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126811⟩, True.intro⟩, True.intro⟩, step126812⟩, True.intro⟩, True.intro⟩, step126813⟩, True.intro⟩, step126814⟩, True.intro⟩
  decide +kernel

theorem step69618 : Forces 13 101 10 [1,3,0,0,6,9,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929344718838c2),(588,p 0xc98b515252812938d1c318818c2),(294,p 0x64c5a8a92940d1c318818c2),(883,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step69619 : Forces 13 101 10 [1,3,0,0,6,0,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126815 : Forces 13 101 11 [1,3,0,0,6,0,5,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step436622 : Forces 13 101 16 [1,3,10,0,6,0,5,7,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step445998 : Forces 13 101 17 [1,3,10,15,6,0,5,7,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445999 : Forces 13 101 17 [1,3,10,15,6,16,5,7,0,8,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step446000 : Forces 13 101 17 [1,3,10,15,6,0,5,7,16,8,9,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step436623 : Forces 13 101 16 [1,3,10,15,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step445998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445999⟩, True.intro⟩, True.intro⟩, step446000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446001 : Forces 13 101 17 [1,3,10,0,6,15,5,7,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446002 : Forces 13 101 17 [1,3,10,16,6,15,5,7,0,8,9,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step446003 : Forces 13 101 17 [1,3,10,0,6,15,5,7,16,8,9,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step436624 : Forces 13 101 16 [1,3,10,0,6,15,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step446001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446004 : Forces 13 101 17 [1,3,10,0,6,0,5,7,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446005 : Forces 13 101 17 [1,3,10,16,6,0,5,7,15,8,9,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step446006 : Forces 13 101 17 [1,3,10,0,6,16,5,7,15,8,9,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step436625 : Forces 13 101 16 [1,3,10,0,6,0,5,7,15,8,9,2] [] Required := by
  refine splitGap ?_ step446004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446005⟩, True.intro⟩, step446006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414748 : Forces 13 101 15 [1,3,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step436622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436623⟩, True.intro⟩, step436624⟩, True.intro⟩, True.intro⟩, step436625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370290 : Forces 13 101 14 [1,3,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step414748
  decide +kernel

theorem step291378 : Forces 13 101 13 [1,3,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step370290
  decide +kernel

theorem step201083 : Forces 13 101 12 [1,3,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step291378
  decide +kernel

theorem step126816 : Forces 13 101 11 [1,3,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201083
  decide +kernel

theorem step370291 : Forces 13 101 14 [1,3,0,10,6,0,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step370292 : Forces 13 101 14 [1,3,13,10,6,0,5,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370293 : Forces 13 101 14 [1,3,0,10,6,13,5,7,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step370294 : Forces 13 101 14 [1,3,0,10,6,0,5,7,13,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step291379 : Forces 13 101 13 [1,3,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step370291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370292⟩, True.intro⟩, True.intro⟩, step370293⟩, True.intro⟩, True.intro⟩, step370294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201084 : Forces 13 101 12 [1,3,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step291379
  decide +kernel

theorem step126817 : Forces 13 101 11 [1,3,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201084
  decide +kernel

theorem step126818 : Forces 13 101 11 [1,3,0,0,6,10,5,7,0,8,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step126819 : Forces 13 101 11 [1,3,0,0,6,0,5,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step69620 : Forces 13 101 10 [1,3,0,0,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step126815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126816⟩, step126817⟩, True.intro⟩, step126818⟩, True.intro⟩, True.intro⟩, step126819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32565 : Forces 13 101 9 [1,3,0,0,6,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step69615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69616⟩, step69617⟩, True.intro⟩, step69618⟩, True.intro⟩, True.intro⟩, step69619⟩, True.intro⟩, step69620⟩, True.intro⟩
  decide +kernel

theorem step69621 : Forces 13 101 10 [1,3,0,0,6,0,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step69622 : Forces 13 101 10 [1,3,9,0,6,0,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step201085 : Forces 13 101 12 [1,3,0,9,6,0,5,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201086 : Forces 13 101 12 [1,3,11,9,6,0,5,7,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step370295 : Forces 13 101 14 [1,3,0,9,6,11,5,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370296 : Forces 13 101 14 [1,3,13,9,6,11,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step370297 : Forces 13 101 14 [1,3,0,9,6,11,5,7,13,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step370298 : Forces 13 101 14 [1,3,0,9,6,11,5,7,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291380 : Forces 13 101 13 [1,3,0,9,6,11,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step370295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370297⟩, step370298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201087 : Forces 13 101 12 [1,3,0,9,6,11,5,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291380
  decide +kernel

theorem step370299 : Forces 13 101 14 [1,3,0,9,6,0,5,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step414749 : Forces 13 101 15 [1,3,13,9,6,0,5,7,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step414750 : Forces 13 101 15 [1,3,13,9,6,14,5,7,11,0,8,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step414751 : Forces 13 101 15 [1,3,13,9,6,0,5,7,11,14,8,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step370300 : Forces 13 101 14 [1,3,13,9,6,0,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step414749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370301 : Forces 13 101 14 [1,3,0,9,6,13,5,7,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step370302 : Forces 13 101 14 [1,3,0,9,6,0,5,7,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step291381 : Forces 13 101 13 [1,3,0,9,6,0,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step370299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370300⟩, True.intro⟩, True.intro⟩, step370301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201088 : Forces 13 101 12 [1,3,0,9,6,0,5,7,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291381
  decide +kernel

theorem step370303 : Forces 13 101 14 [1,3,0,9,6,0,5,7,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step414752 : Forces 13 101 15 [1,3,13,9,6,0,5,7,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step414753 : Forces 13 101 15 [1,3,13,9,6,14,5,7,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step414754 : Forces 13 101 15 [1,3,13,9,6,0,5,7,14,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step370304 : Forces 13 101 14 [1,3,13,9,6,0,5,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step414752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414753⟩, True.intro⟩, True.intro⟩, step414754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370305 : Forces 13 101 14 [1,3,0,9,6,13,5,7,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step414755 : Forces 13 101 15 [1,3,0,9,6,0,5,7,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414756 : Forces 13 101 15 [1,3,14,9,6,0,5,7,13,11,8,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step414757 : Forces 13 101 15 [1,3,0,9,6,14,5,7,13,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step370306 : Forces 13 101 14 [1,3,0,9,6,0,5,7,13,11,8,2] [] Required := by
  refine splitGap ?_ step414755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414756⟩, True.intro⟩, True.intro⟩, step414757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291382 : Forces 13 101 13 [1,3,0,9,6,0,5,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step370303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370304⟩, True.intro⟩, True.intro⟩, step370305⟩, True.intro⟩, True.intro⟩, step370306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201089 : Forces 13 101 12 [1,3,0,9,6,0,5,7,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step291382
  decide +kernel

theorem step126820 : Forces 13 101 11 [1,3,0,9,6,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step201085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201086⟩, True.intro⟩, True.intro⟩, step201087⟩, True.intro⟩, True.intro⟩, step201088⟩, step201089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69623 : Forces 13 101 10 [1,3,0,9,6,0,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126820
  decide +kernel

theorem step201090 : Forces 13 101 12 [1,3,0,0,6,9,5,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201091 : Forces 13 101 12 [1,3,11,0,6,9,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step370307 : Forces 13 101 14 [1,3,0,11,6,9,5,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370308 : Forces 13 101 14 [1,3,13,11,6,9,5,7,0,0,8,2] [] Required := by
  refine collision 1 4 4 8 27 ?_
  decide +kernel

theorem step370309 : Forces 13 101 14 [1,3,0,11,6,9,5,7,13,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step370310 : Forces 13 101 14 [1,3,0,11,6,9,5,7,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step291383 : Forces 13 101 13 [1,3,0,11,6,9,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step370307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370309⟩, step370310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201092 : Forces 13 101 12 [1,3,0,11,6,9,5,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291383
  decide +kernel

theorem step201093 : Forces 13 101 12 [1,3,0,0,6,9,5,7,11,0,8,2] [] Required := by
  refine priced 10000 [(204,p 0xc98a48c520628e294614a29344718838c2),(1633,p 0xc94a48d1c318818c2),(612,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step201094 : Forces 13 101 12 [1,3,0,0,6,9,5,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step126821 : Forces 13 101 11 [1,3,0,0,6,9,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step201090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201091⟩, step201092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201093⟩, step201094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69624 : Forces 13 101 10 [1,3,0,0,6,9,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126821
  decide +kernel

theorem step201095 : Forces 13 101 12 [1,3,0,0,6,0,5,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step370311 : Forces 13 101 14 [1,3,11,0,6,0,5,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step449647 : Forces 13 101 18 [1,3,11,13,6,0,5,7,9,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449648 : Forces 13 101 18 [1,3,11,13,6,17,5,7,9,0,8,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step449649 : Forces 13 101 18 [1,3,11,13,6,0,5,7,9,17,8,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step446007 : Forces 13 101 17 [1,3,11,13,6,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step449647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436626 : Forces 13 101 16 [1,3,11,13,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step446007
  decide +kernel

theorem step414758 : Forces 13 101 15 [1,3,11,13,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step436626
  decide +kernel

theorem step370312 : Forces 13 101 14 [1,3,11,13,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step414758
  decide +kernel

theorem step370313 : Forces 13 101 14 [1,3,11,0,6,13,5,7,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step370314 : Forces 13 101 14 [1,3,11,0,6,0,5,7,9,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step291384 : Forces 13 101 13 [1,3,11,0,6,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step370311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370312⟩, True.intro⟩, step370313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201096 : Forces 13 101 12 [1,3,11,0,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291384
  decide +kernel

theorem step370315 : Forces 13 101 14 [1,3,0,11,6,0,5,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step370316 : Forces 13 101 14 [1,3,13,11,6,0,5,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370317 : Forces 13 101 14 [1,3,0,11,6,13,5,7,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step370318 : Forces 13 101 14 [1,3,0,11,6,0,5,7,9,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step291385 : Forces 13 101 13 [1,3,0,11,6,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step370315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370316⟩, True.intro⟩, True.intro⟩, step370317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201097 : Forces 13 101 12 [1,3,0,11,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291385
  decide +kernel

theorem step201098 : Forces 13 101 12 [1,3,0,0,6,11,5,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step201099 : Forces 13 101 12 [1,3,0,0,6,0,5,7,9,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step126822 : Forces 13 101 11 [1,3,0,0,6,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step201095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201096⟩, step201097⟩, True.intro⟩, step201098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69625 : Forces 13 101 10 [1,3,0,0,6,0,5,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126822
  decide +kernel

theorem step201100 : Forces 13 101 12 [1,3,0,0,6,0,5,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step370319 : Forces 13 101 14 [1,3,11,0,6,0,5,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step370320 : Forces 13 101 14 [1,3,11,13,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step370321 : Forces 13 101 14 [1,3,11,0,6,13,5,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step446008 : Forces 13 101 17 [1,3,11,0,6,0,5,7,13,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446009 : Forces 13 101 17 [1,3,11,16,6,0,5,7,13,9,8,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step446010 : Forces 13 101 17 [1,3,11,0,6,16,5,7,13,9,8,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step436627 : Forces 13 101 16 [1,3,11,0,6,0,5,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step446008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446009⟩, True.intro⟩, step446010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414759 : Forces 13 101 15 [1,3,11,0,6,0,5,7,13,9,8,2] [] Required := by
  refine advance 0 3 ?_ step436627
  decide +kernel

theorem step370322 : Forces 13 101 14 [1,3,11,0,6,0,5,7,13,9,8,2] [] Required := by
  refine advance 1 3 ?_ step414759
  decide +kernel

theorem step291386 : Forces 13 101 13 [1,3,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step370319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370320⟩, True.intro⟩, step370321⟩, True.intro⟩, True.intro⟩, step370322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201101 : Forces 13 101 12 [1,3,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step291386
  decide +kernel

theorem step201102 : Forces 13 101 12 [1,3,0,11,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step201103 : Forces 13 101 12 [1,3,0,0,6,11,5,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201104 : Forces 13 101 12 [1,3,0,0,6,0,5,7,11,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step126823 : Forces 13 101 11 [1,3,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step201100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201101⟩, step201102⟩, True.intro⟩, step201103⟩, True.intro⟩, True.intro⟩, step201104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69626 : Forces 13 101 10 [1,3,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126823
  decide +kernel

theorem step32566 : Forces 13 101 9 [1,3,0,0,6,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step69621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69622⟩, step69623⟩, True.intro⟩, step69624⟩, True.intro⟩, True.intro⟩, step69625⟩, step69626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14527 : Forces 13 101 8 [1,3,0,0,6,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32561⟩, step32562⟩, True.intro⟩, step32563⟩, True.intro⟩, True.intro⟩, step32564⟩, step32565⟩, step32566⟩, True.intro⟩
  decide +kernel

end Pure13L101
