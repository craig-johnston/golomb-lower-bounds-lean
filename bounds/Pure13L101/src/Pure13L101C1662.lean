import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42923 : Forces 13 101 9 [1,0,7,0,0,6,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step231831 : Forces 13 101 12 [1,8,7,0,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step326391 : Forces 13 101 13 [1,8,7,11,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step326392 : Forces 13 101 13 [1,8,7,11,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step326393 : Forces 13 101 13 [1,8,7,11,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step392579 : Forces 13 101 14 [1,8,7,11,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427353 : Forces 13 101 15 [1,8,7,11,13,6,4,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427354 : Forces 13 101 15 [1,8,7,11,13,6,4,14,12,0,3,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step427355 : Forces 13 101 15 [1,8,7,11,13,6,4,0,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392580 : Forces 13 101 14 [1,8,7,11,13,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step427353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427354⟩, True.intro⟩, step427355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427356 : Forces 13 101 15 [1,8,7,11,0,6,4,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427357 : Forces 13 101 15 [1,8,7,11,14,6,4,13,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step427358 : Forces 13 101 15 [1,8,7,11,0,6,4,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step392581 : Forces 13 101 14 [1,8,7,11,0,6,4,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step427356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392582 : Forces 13 101 14 [1,8,7,11,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326394 : Forces 13 101 13 [1,8,7,11,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392580⟩, True.intro⟩, True.intro⟩, step392581⟩, True.intro⟩, step392582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326395 : Forces 13 101 13 [1,8,7,11,0,6,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231832 : Forces 13 101 12 [1,8,7,11,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326392⟩, True.intro⟩, True.intro⟩, step326393⟩, step326394⟩, step326395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326396 : Forces 13 101 13 [1,8,7,0,11,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step326397 : Forces 13 101 13 [1,8,7,12,11,6,4,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65344841c420c)] ?_
  decide +kernel

theorem step326398 : Forces 13 101 13 [1,8,7,0,11,6,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step392583 : Forces 13 101 14 [1,8,7,0,11,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427359 : Forces 13 101 15 [1,8,7,13,11,6,4,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427360 : Forces 13 101 15 [1,8,7,13,11,6,4,14,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step427361 : Forces 13 101 15 [1,8,7,13,11,6,4,0,12,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step392584 : Forces 13 101 14 [1,8,7,13,11,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step427359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427360⟩, True.intro⟩, step427361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392585 : Forces 13 101 14 [1,8,7,0,11,6,4,13,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step392586 : Forces 13 101 14 [1,8,7,0,11,6,4,0,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step326399 : Forces 13 101 13 [1,8,7,0,11,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392585⟩, True.intro⟩, step392586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326400 : Forces 13 101 13 [1,8,7,0,11,6,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231833 : Forces 13 101 12 [1,8,7,0,11,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326398⟩, step326399⟩, step326400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231834 : Forces 13 101 12 [1,8,7,0,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step326401 : Forces 13 101 13 [1,8,7,0,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392587 : Forces 13 101 14 [1,8,7,12,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392588 : Forces 13 101 14 [1,8,7,12,13,6,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step392589 : Forces 13 101 14 [1,8,7,12,0,6,4,13,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step392590 : Forces 13 101 14 [1,8,7,12,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step326402 : Forces 13 101 13 [1,8,7,12,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392588⟩, True.intro⟩, True.intro⟩, step392589⟩, True.intro⟩, step392590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392591 : Forces 13 101 14 [1,8,7,0,12,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427362 : Forces 13 101 15 [1,8,7,13,12,6,4,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427363 : Forces 13 101 15 [1,8,7,13,12,6,4,14,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step427364 : Forces 13 101 15 [1,8,7,13,12,6,4,0,11,14,3,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step392592 : Forces 13 101 14 [1,8,7,13,12,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step427362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427363⟩, True.intro⟩, step427364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427365 : Forces 13 101 15 [1,8,7,0,12,6,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450981 : Forces 13 101 20 [1,8,7,14,12,6,4,13,11,0,3,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450982 : Forces 13 101 20 [1,8,7,14,12,6,4,13,11,19,3,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step450849 : Forces 13 101 19 [1,8,7,14,12,6,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step450981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450398 : Forces 13 101 18 [1,8,7,14,12,6,4,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step450849
  decide +kernel

theorem step448741 : Forces 13 101 17 [1,8,7,14,12,6,4,13,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450398
  decide +kernel

theorem step442647 : Forces 13 101 16 [1,8,7,14,12,6,4,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448741
  decide +kernel

theorem step427366 : Forces 13 101 15 [1,8,7,14,12,6,4,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step442647
  decide +kernel

theorem step427367 : Forces 13 101 15 [1,8,7,0,12,6,4,13,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step392593 : Forces 13 101 14 [1,8,7,0,12,6,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step427365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392594 : Forces 13 101 14 [1,8,7,0,12,6,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326403 : Forces 13 101 13 [1,8,7,0,12,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392593⟩, True.intro⟩, step392594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326404 : Forces 13 101 13 [1,8,7,0,0,6,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step326405 : Forces 13 101 13 [1,8,7,0,0,6,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231835 : Forces 13 101 12 [1,8,7,0,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326402⟩, step326403⟩, True.intro⟩, True.intro⟩, step326404⟩, True.intro⟩, step326405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231836 : Forces 13 101 12 [1,8,7,0,0,6,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151786 : Forces 13 101 11 [1,8,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231832⟩, step231833⟩, True.intro⟩, True.intro⟩, step231834⟩, step231835⟩, step231836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89144 : Forces 13 101 10 [1,8,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151786
  decide +kernel

theorem step42924 : Forces 13 101 9 [1,8,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89144
  decide +kernel

theorem step89145 : Forces 13 101 10 [1,0,7,8,0,6,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step89146 : Forces 13 101 10 [1,9,7,8,0,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89147 : Forces 13 101 10 [1,0,7,8,9,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step231837 : Forces 13 101 12 [1,0,7,8,0,6,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231838 : Forces 13 101 12 [1,11,7,8,0,6,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step231839 : Forces 13 101 12 [1,0,7,8,11,6,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step326406 : Forces 13 101 13 [1,0,7,8,0,6,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step326407 : Forces 13 101 13 [1,12,7,8,0,6,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step326408 : Forces 13 101 13 [1,0,7,8,12,6,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step326409 : Forces 13 101 13 [1,0,7,8,0,6,4,9,11,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step231840 : Forces 13 101 12 [1,0,7,8,0,6,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step326406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326407⟩, True.intro⟩, True.intro⟩, step326408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231841 : Forces 13 101 12 [1,0,7,8,0,6,4,9,0,11,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step151787 : Forces 13 101 11 [1,0,7,8,0,6,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231838⟩, True.intro⟩, True.intro⟩, step231839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231840⟩, step231841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89148 : Forces 13 101 10 [1,0,7,8,0,6,4,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151787
  decide +kernel

theorem step89149 : Forces 13 101 10 [1,0,7,8,0,6,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step231842 : Forces 13 101 12 [1,0,7,8,0,6,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step231843 : Forces 13 101 12 [1,11,7,8,0,6,4,0,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step231844 : Forces 13 101 12 [1,0,7,8,11,6,4,0,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step231845 : Forces 13 101 12 [1,0,7,8,0,6,4,11,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step231846 : Forces 13 101 12 [1,0,7,8,0,6,4,0,11,9,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32520e25062239481ca3122082),(92,p 0x264a0e21061e394818a3122082),(1297,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step151788 : Forces 13 101 11 [1,0,7,8,0,6,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231843⟩, True.intro⟩, True.intro⟩, step231844⟩, True.intro⟩, True.intro⟩, step231845⟩, step231846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89150 : Forces 13 101 10 [1,0,7,8,0,6,4,0,0,9,3,2] [] Required := by
  refine advance 5 7 ?_ step151788
  decide +kernel

theorem step42925 : Forces 13 101 9 [1,0,7,8,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89146⟩, True.intro⟩, True.intro⟩, step89147⟩, True.intro⟩, True.intro⟩, step89148⟩, step89149⟩, step89150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89151 : Forces 13 101 10 [1,0,7,0,8,6,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step89152 : Forces 13 101 10 [1,9,7,0,8,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89153 : Forces 13 101 10 [1,0,7,9,8,6,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step89154 : Forces 13 101 10 [1,0,7,0,8,6,4,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step231847 : Forces 13 101 12 [1,0,7,0,8,6,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step231848 : Forces 13 101 12 [1,11,7,0,8,6,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step231849 : Forces 13 101 12 [1,0,7,11,8,6,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step231850 : Forces 13 101 12 [1,0,7,0,8,6,4,11,9,0,3,2] [] Required := by
  refine priced 10000 [(156,p 0xc98a48c520628e314614a29320831e3882),(469,p 0xc98a48d14830e1882),(1563,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step231851 : Forces 13 101 12 [1,0,7,0,8,6,4,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step151789 : Forces 13 101 11 [1,0,7,0,8,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231848⟩, True.intro⟩, step231849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231850⟩, True.intro⟩, step231851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89155 : Forces 13 101 10 [1,0,7,0,8,6,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151789
  decide +kernel

theorem step89156 : Forces 13 101 10 [1,0,7,0,8,6,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step42926 : Forces 13 101 9 [1,0,7,0,8,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89152⟩, True.intro⟩, step89153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89154⟩, step89155⟩, step89156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89157 : Forces 13 101 10 [1,0,7,0,0,6,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step89158 : Forces 13 101 10 [1,9,7,0,0,6,4,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step231852 : Forces 13 101 12 [1,0,7,9,0,6,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231853 : Forces 13 101 12 [1,11,7,9,0,6,4,8,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 12 ?_
  decide +kernel

theorem step231854 : Forces 13 101 12 [1,0,7,9,11,6,4,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step231855 : Forces 13 101 12 [1,0,7,9,0,6,4,8,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step231856 : Forces 13 101 12 [1,0,7,9,0,6,4,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151790 : Forces 13 101 11 [1,0,7,9,0,6,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231853⟩, True.intro⟩, True.intro⟩, step231854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231855⟩, step231856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89159 : Forces 13 101 10 [1,0,7,9,0,6,4,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151790
  decide +kernel

theorem step89160 : Forces 13 101 10 [1,0,7,0,9,6,4,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step89161 : Forces 13 101 10 [1,0,7,0,0,6,4,8,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19314918a40c51c5a8c4d11c83162882),(833,p 0x5a9434910830e1882),(555,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step89162 : Forces 13 101 10 [1,0,7,0,0,6,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42927 : Forces 13 101 9 [1,0,7,0,0,6,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step89157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89158⟩, True.intro⟩, step89159⟩, step89160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89161⟩, step89162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89163 : Forces 13 101 10 [1,0,7,0,0,6,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step89164 : Forces 13 101 10 [1,9,7,0,0,6,4,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89165 : Forces 13 101 10 [1,0,7,9,0,6,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step231857 : Forces 13 101 12 [1,0,7,0,9,6,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step231858 : Forces 13 101 12 [1,11,7,0,9,6,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step231859 : Forces 13 101 12 [1,0,7,11,9,6,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step231860 : Forces 13 101 12 [1,0,7,0,9,6,4,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step231861 : Forces 13 101 12 [1,0,7,0,9,6,4,0,8,11,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step151791 : Forces 13 101 11 [1,0,7,0,9,6,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231858⟩, True.intro⟩, step231859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231860⟩, True.intro⟩, step231861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89166 : Forces 13 101 10 [1,0,7,0,9,6,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151791
  decide +kernel

theorem step89167 : Forces 13 101 10 [1,0,7,0,0,6,4,9,8,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x19314918a40c51c628c4d320831a3082),(1250,p 0x629434910830e1882),(416,p 0x10840a1082)] ?_
  decide +kernel

theorem step89168 : Forces 13 101 10 [1,0,7,0,0,6,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42928 : Forces 13 101 9 [1,0,7,0,0,6,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step89163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89164⟩, True.intro⟩, step89165⟩, step89166⟩, True.intro⟩, True.intro⟩, step89167⟩, True.intro⟩, step89168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89169 : Forces 13 101 10 [1,0,7,0,0,6,4,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step89170 : Forces 13 101 10 [1,9,7,0,0,6,4,0,0,8,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step326410 : Forces 13 101 13 [1,0,7,9,0,6,4,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step326411 : Forces 13 101 13 [1,12,7,9,0,6,4,0,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step326412 : Forces 13 101 13 [1,0,7,9,12,6,4,0,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e2106122082)] ?_
  decide +kernel

theorem step326413 : Forces 13 101 13 [1,0,7,9,0,6,4,12,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step326414 : Forces 13 101 13 [1,0,7,9,0,6,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830f14a40e1882)] ?_
  decide +kernel

theorem step231862 : Forces 13 101 12 [1,0,7,9,0,6,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step326410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326411⟩, True.intro⟩, True.intro⟩, step326412⟩, True.intro⟩, True.intro⟩, step326413⟩, step326414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151792 : Forces 13 101 11 [1,0,7,9,0,6,4,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step231862
  decide +kernel

theorem step89171 : Forces 13 101 10 [1,0,7,9,0,6,4,0,0,8,3,2] [] Required := by
  refine advance 5 7 ?_ step151792
  decide +kernel

theorem step89172 : Forces 13 101 10 [1,0,7,0,9,6,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step89173 : Forces 13 101 10 [1,0,7,0,0,6,4,9,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89174 : Forces 13 101 10 [1,0,7,0,0,6,4,0,9,8,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42929 : Forces 13 101 9 [1,0,7,0,0,6,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step89169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89170⟩, True.intro⟩, step89171⟩, step89172⟩, True.intro⟩, True.intro⟩, step89173⟩, step89174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19271 : Forces 13 101 8 [1,0,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42924⟩, True.intro⟩, step42925⟩, step42926⟩, True.intro⟩, True.intro⟩, step42927⟩, step42928⟩, step42929⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
