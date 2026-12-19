import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32490 : Forces 13 101 9 [1,3,6,0,0,0,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step32491 : Forces 13 101 9 [1,3,6,8,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step200763 : Forces 13 101 12 [1,3,6,0,8,0,5,0,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step200764 : Forces 13 101 12 [1,3,6,11,8,0,5,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4653250722398a),(1,p 0x3262d4553250722398a)] ?_
  decide +kernel

theorem step290967 : Forces 13 101 13 [1,3,6,0,8,11,5,0,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step290968 : Forces 13 101 13 [1,3,6,12,8,11,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step370084 : Forces 13 101 14 [1,3,6,0,8,11,5,12,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370085 : Forces 13 101 14 [1,3,6,13,8,11,5,12,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step414622 : Forces 13 101 15 [1,3,6,0,8,11,5,12,13,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step414623 : Forces 13 101 15 [1,3,6,14,8,11,5,12,13,7,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step414624 : Forces 13 101 15 [1,3,6,0,8,11,5,12,13,7,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step370086 : Forces 13 101 14 [1,3,6,0,8,11,5,12,13,7,0,2] [] Required := by
  refine splitGap ?_ step414622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414624⟩, True.intro⟩
  decide +kernel

theorem step414625 : Forces 13 101 15 [1,3,6,0,8,11,5,12,0,7,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step414626 : Forces 13 101 15 [1,3,6,14,8,11,5,12,0,7,13,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step414627 : Forces 13 101 15 [1,3,6,0,8,11,5,12,14,7,13,2] [] Required := by
  refine collision 4 8 8 12 36 ?_
  decide +kernel

theorem step370087 : Forces 13 101 14 [1,3,6,0,8,11,5,12,0,7,13,2] [] Required := by
  refine splitGap ?_ step414625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290969 : Forces 13 101 13 [1,3,6,0,8,11,5,12,0,7,0,2] [] Required := by
  refine splitGap ?_ step370084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370086⟩, True.intro⟩, step370087⟩, True.intro⟩
  decide +kernel

theorem step290970 : Forces 13 101 13 [1,3,6,0,8,11,5,0,12,7,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step290971 : Forces 13 101 13 [1,3,6,0,8,11,5,0,0,7,12,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200765 : Forces 13 101 12 [1,3,6,0,8,11,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step290967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290969⟩, step290970⟩, True.intro⟩, step290971⟩, True.intro⟩
  decide +kernel

theorem step290972 : Forces 13 101 13 [1,3,6,0,8,0,5,11,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step290973 : Forces 13 101 13 [1,3,6,12,8,0,5,11,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step370088 : Forces 13 101 14 [1,3,6,0,8,12,5,11,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370089 : Forces 13 101 14 [1,3,6,13,8,12,5,11,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step370090 : Forces 13 101 14 [1,3,6,0,8,12,5,11,13,7,0,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step370091 : Forces 13 101 14 [1,3,6,0,8,12,5,11,0,7,13,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step290974 : Forces 13 101 13 [1,3,6,0,8,12,5,11,0,7,0,2] [] Required := by
  refine splitGap ?_ step370088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370090⟩, True.intro⟩, step370091⟩, True.intro⟩
  decide +kernel

theorem step370092 : Forces 13 101 14 [1,3,6,0,8,0,5,11,12,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step370093 : Forces 13 101 14 [1,3,6,13,8,0,5,11,12,7,0,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step414628 : Forces 13 101 15 [1,3,6,0,8,13,5,11,12,7,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step414629 : Forces 13 101 15 [1,3,6,14,8,13,5,11,12,7,0,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step414630 : Forces 13 101 15 [1,3,6,0,8,13,5,11,12,7,14,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step370094 : Forces 13 101 14 [1,3,6,0,8,13,5,11,12,7,0,2] [] Required := by
  refine splitGap ?_ step414628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414630⟩, True.intro⟩
  decide +kernel

theorem step414631 : Forces 13 101 15 [1,3,6,0,8,0,5,11,12,7,13,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step414632 : Forces 13 101 15 [1,3,6,14,8,0,5,11,12,7,13,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step414633 : Forces 13 101 15 [1,3,6,0,8,14,5,11,12,7,13,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step370095 : Forces 13 101 14 [1,3,6,0,8,0,5,11,12,7,13,2] [] Required := by
  refine splitGap ?_ step414631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414632⟩, True.intro⟩, step414633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290975 : Forces 13 101 13 [1,3,6,0,8,0,5,11,12,7,0,2] [] Required := by
  refine splitGap ?_ step370092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370093⟩, True.intro⟩, step370094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370095⟩, True.intro⟩
  decide +kernel

theorem step370096 : Forces 13 101 14 [1,3,6,0,8,0,5,11,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step370097 : Forces 13 101 14 [1,3,6,13,8,0,5,11,0,7,12,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step370098 : Forces 13 101 14 [1,3,6,0,8,13,5,11,0,7,12,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370099 : Forces 13 101 14 [1,3,6,0,8,0,5,11,13,7,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step290976 : Forces 13 101 13 [1,3,6,0,8,0,5,11,0,7,12,2] [] Required := by
  refine splitGap ?_ step370096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370097⟩, True.intro⟩, step370098⟩, True.intro⟩, True.intro⟩, step370099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200766 : Forces 13 101 12 [1,3,6,0,8,0,5,11,0,7,0,2] [] Required := by
  refine splitGap ?_ step290972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290973⟩, True.intro⟩, step290974⟩, True.intro⟩, True.intro⟩, step290975⟩, True.intro⟩, step290976⟩, True.intro⟩
  decide +kernel

theorem step290977 : Forces 13 101 13 [1,3,6,0,8,0,5,0,11,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step290978 : Forces 13 101 13 [1,3,6,12,8,0,5,0,11,7,0,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step370100 : Forces 13 101 14 [1,3,6,0,8,12,5,0,11,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370101 : Forces 13 101 14 [1,3,6,13,8,12,5,0,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step370102 : Forces 13 101 14 [1,3,6,0,8,12,5,13,11,7,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step370103 : Forces 13 101 14 [1,3,6,0,8,12,5,0,11,7,13,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step290979 : Forces 13 101 13 [1,3,6,0,8,12,5,0,11,7,0,2] [] Required := by
  refine splitGap ?_ step370100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370102⟩, True.intro⟩, True.intro⟩, step370103⟩, True.intro⟩
  decide +kernel

theorem step370104 : Forces 13 101 14 [1,3,6,0,8,0,5,12,11,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step370105 : Forces 13 101 14 [1,3,6,13,8,0,5,12,11,7,0,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step370106 : Forces 13 101 14 [1,3,6,0,8,13,5,12,11,7,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step370107 : Forces 13 101 14 [1,3,6,0,8,0,5,12,11,7,13,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step290980 : Forces 13 101 13 [1,3,6,0,8,0,5,12,11,7,0,2] [] Required := by
  refine splitGap ?_ step370104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370105⟩, True.intro⟩, step370106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370107⟩, True.intro⟩
  decide +kernel

theorem step370108 : Forces 13 101 14 [1,3,6,0,8,0,5,0,11,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370109 : Forces 13 101 14 [1,3,6,13,8,0,5,0,11,7,12,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step370110 : Forces 13 101 14 [1,3,6,0,8,13,5,0,11,7,12,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step370111 : Forces 13 101 14 [1,3,6,0,8,0,5,13,11,7,12,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step290981 : Forces 13 101 13 [1,3,6,0,8,0,5,0,11,7,12,2] [] Required := by
  refine splitGap ?_ step370108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370109⟩, True.intro⟩, step370110⟩, True.intro⟩, step370111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200767 : Forces 13 101 12 [1,3,6,0,8,0,5,0,11,7,0,2] [] Required := by
  refine splitGap ?_ step290977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290978⟩, True.intro⟩, step290979⟩, True.intro⟩, step290980⟩, True.intro⟩, True.intro⟩, step290981⟩, True.intro⟩
  decide +kernel

theorem step200768 : Forces 13 101 12 [1,3,6,0,8,0,5,0,0,7,11,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa4a0e44731458a41852082902),(1111,p 0xaa6420e3c731458841842082102),(2777,p 0x4c8420318c)] ?_
  decide +kernel

theorem step126497 : Forces 13 101 11 [1,3,6,0,8,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step200763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200764⟩, True.intro⟩, step200765⟩, True.intro⟩, step200766⟩, step200767⟩, True.intro⟩, step200768⟩, True.intro⟩
  decide +kernel

theorem step69411 : Forces 13 101 10 [1,3,6,0,8,0,5,0,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step126497
  decide +kernel

theorem step32492 : Forces 13 101 9 [1,3,6,0,8,0,5,0,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step69411
  decide +kernel

theorem step32493 : Forces 13 101 9 [1,3,6,0,0,8,5,0,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e58841842082102),(1666,p 0x18b5952108162108),(1667,p 0x4c8420294a)] ?_
  decide +kernel

theorem step32494 : Forces 13 101 9 [1,3,6,0,0,0,5,8,0,7,0,2] [] Required := by
  refine priced 10002 [(278,p 0x64c5a8a94940949c89e58a41852082902),(1389,p 0x64c5a8a94940949c89e58841842082102),(833,p 0x18b5894a47962108),(833,p 0x18b5894a4294a)] ?_
  decide +kernel

theorem step32495 : Forces 13 101 9 [1,3,6,0,0,0,5,0,8,7,0,2] [] Required := by
  refine priced 10002 [(238,p 0x64c5a862d254a41c9a268a41852082902),(714,p 0x64c5a862d254941c89e58a41842082102),(715,p 0x64c5a862d254941c79e58841842082102),(1428,p 0x1a294a),(238,p 0x318c)] ?_
  decide +kernel

theorem step32496 : Forces 13 101 9 [1,3,6,0,0,0,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14513 : Forces 13 101 8 [1,3,6,0,0,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32491⟩, step32492⟩, step32493⟩, True.intro⟩, step32494⟩, step32495⟩, True.intro⟩, step32496⟩, True.intro⟩
  decide +kernel

theorem step14514 : Forces 13 101 8 [1,3,6,0,0,0,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step14515 : Forces 13 101 8 [1,3,0,6,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step14516 : Forces 13 101 8 [1,3,7,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step32497 : Forces 13 101 9 [1,3,0,6,7,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32498 : Forces 13 101 9 [1,3,8,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step32499 : Forces 13 101 9 [1,3,0,6,7,8,5,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step32500 : Forces 13 101 9 [1,3,0,6,7,0,5,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step69412 : Forces 13 101 10 [1,3,0,6,7,0,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69413 : Forces 13 101 10 [1,3,9,6,7,0,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step69414 : Forces 13 101 10 [1,3,0,6,7,9,5,0,8,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step69415 : Forces 13 101 10 [1,3,0,6,7,0,5,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step126498 : Forces 13 101 11 [1,3,0,6,7,0,5,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126499 : Forces 13 101 11 [1,3,10,6,7,0,5,0,8,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step126500 : Forces 13 101 11 [1,3,0,6,7,10,5,0,8,9,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step126501 : Forces 13 101 11 [1,3,0,6,7,0,5,10,8,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200769 : Forces 13 101 12 [1,3,0,6,7,0,5,0,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200770 : Forces 13 101 12 [1,3,11,6,7,0,5,0,8,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step200771 : Forces 13 101 12 [1,3,0,6,7,11,5,0,8,9,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step200772 : Forces 13 101 12 [1,3,0,6,7,0,5,11,8,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step126502 : Forces 13 101 11 [1,3,0,6,7,0,5,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step200769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200770⟩, True.intro⟩, True.intro⟩, step200771⟩, True.intro⟩, step200772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69416 : Forces 13 101 10 [1,3,0,6,7,0,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step126498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126499⟩, True.intro⟩, True.intro⟩, step126500⟩, True.intro⟩, step126501⟩, True.intro⟩, True.intro⟩, step126502⟩, True.intro⟩
  decide +kernel

theorem step126503 : Forces 13 101 11 [1,3,0,6,7,0,5,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126504 : Forces 13 101 11 [1,3,10,6,7,0,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step290982 : Forces 13 101 13 [1,3,0,6,7,10,5,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290983 : Forces 13 101 13 [1,3,12,6,7,10,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290984 : Forces 13 101 13 [1,3,0,6,7,10,5,12,8,0,9,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step290985 : Forces 13 101 13 [1,3,0,6,7,10,5,0,8,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step200773 : Forces 13 101 12 [1,3,0,6,7,10,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step290982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290984⟩, True.intro⟩, step290985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126505 : Forces 13 101 11 [1,3,0,6,7,10,5,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step200773
  decide +kernel

theorem step126506 : Forces 13 101 11 [1,3,0,6,7,0,5,10,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step290986 : Forces 13 101 13 [1,3,0,6,7,0,5,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step290987 : Forces 13 101 13 [1,3,12,6,7,0,5,0,8,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step290988 : Forces 13 101 13 [1,3,0,6,7,12,5,0,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step290989 : Forces 13 101 13 [1,3,0,6,7,0,5,12,8,10,9,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step200774 : Forces 13 101 12 [1,3,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step290986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290987⟩, True.intro⟩, True.intro⟩, step290988⟩, True.intro⟩, step290989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126507 : Forces 13 101 11 [1,3,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step200774
  decide +kernel

theorem step69417 : Forces 13 101 10 [1,3,0,6,7,0,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step126503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126504⟩, True.intro⟩, True.intro⟩, step126505⟩, True.intro⟩, step126506⟩, True.intro⟩, step126507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32501 : Forces 13 101 9 [1,3,0,6,7,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69413⟩, True.intro⟩, True.intro⟩, step69414⟩, True.intro⟩, step69415⟩, True.intro⟩, step69416⟩, step69417⟩, True.intro⟩
  decide +kernel

theorem step69418 : Forces 13 101 10 [1,3,0,6,7,0,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69419 : Forces 13 101 10 [1,3,9,6,7,0,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step126508 : Forces 13 101 11 [1,3,0,6,7,9,5,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126509 : Forces 13 101 11 [1,3,10,6,7,9,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step126510 : Forces 13 101 11 [1,3,0,6,7,9,5,10,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126511 : Forces 13 101 11 [1,3,0,6,7,9,5,0,10,8,0,2] [] Required := by
  refine priced 42 [(1,p 0x19316a18b499310714830a4144a083c718838c2),(3,p 0xc98b50c5a4a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step200775 : Forces 13 101 12 [1,3,0,6,7,9,5,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step200776 : Forces 13 101 12 [1,3,11,6,7,9,5,0,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step200777 : Forces 13 101 12 [1,3,0,6,7,9,5,11,0,8,10,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step436596 : Forces 13 101 16 [1,3,0,6,7,9,5,0,11,8,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436597 : Forces 13 101 16 [1,3,15,6,7,9,5,0,11,8,10,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436598 : Forces 13 101 16 [1,3,0,6,7,9,5,15,11,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step414634 : Forces 13 101 15 [1,3,0,6,7,9,5,0,11,8,10,2] [] Required := by
  refine splitGap ?_ step436596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370112 : Forces 13 101 14 [1,3,0,6,7,9,5,0,11,8,10,2] [] Required := by
  refine advance 5 7 ?_ step414634
  decide +kernel

theorem step290990 : Forces 13 101 13 [1,3,0,6,7,9,5,0,11,8,10,2] [] Required := by
  refine advance 3 5 ?_ step370112
  decide +kernel

theorem step200778 : Forces 13 101 12 [1,3,0,6,7,9,5,0,11,8,10,2] [] Required := by
  refine advance 10 12 ?_ step290990
  decide +kernel

theorem step126512 : Forces 13 101 11 [1,3,0,6,7,9,5,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step200775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200777⟩, step200778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69420 : Forces 13 101 10 [1,3,0,6,7,9,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step126508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126510⟩, step126511⟩, True.intro⟩, step126512⟩, True.intro⟩
  decide +kernel

theorem step126513 : Forces 13 101 11 [1,3,0,6,7,0,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126514 : Forces 13 101 11 [1,3,10,6,7,0,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step126515 : Forces 13 101 11 [1,3,0,6,7,10,5,9,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126516 : Forces 13 101 11 [1,3,0,6,7,0,5,9,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200779 : Forces 13 101 12 [1,3,0,6,7,0,5,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200780 : Forces 13 101 12 [1,3,11,6,7,0,5,9,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step200781 : Forces 13 101 12 [1,3,0,6,7,11,5,9,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step200782 : Forces 13 101 12 [1,3,0,6,7,0,5,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step126517 : Forces 13 101 11 [1,3,0,6,7,0,5,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step200779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200780⟩, True.intro⟩, True.intro⟩, step200781⟩, True.intro⟩, True.intro⟩, step200782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69421 : Forces 13 101 10 [1,3,0,6,7,0,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step126513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126514⟩, True.intro⟩, True.intro⟩, step126515⟩, True.intro⟩, True.intro⟩, step126516⟩, True.intro⟩, step126517⟩, True.intro⟩
  decide +kernel

theorem step126518 : Forces 13 101 11 [1,3,0,6,7,0,5,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126519 : Forces 13 101 11 [1,3,10,6,7,0,5,0,9,8,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step126520 : Forces 13 101 11 [1,3,0,6,7,10,5,0,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step126521 : Forces 13 101 11 [1,3,0,6,7,0,5,10,9,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200783 : Forces 13 101 12 [1,3,0,6,7,0,5,0,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200784 : Forces 13 101 12 [1,3,11,6,7,0,5,0,9,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step200785 : Forces 13 101 12 [1,3,0,6,7,11,5,0,9,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step200786 : Forces 13 101 12 [1,3,0,6,7,0,5,11,9,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step126522 : Forces 13 101 11 [1,3,0,6,7,0,5,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step200783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200784⟩, True.intro⟩, True.intro⟩, step200785⟩, True.intro⟩, step200786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69422 : Forces 13 101 10 [1,3,0,6,7,0,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step126518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126519⟩, True.intro⟩, True.intro⟩, step126520⟩, True.intro⟩, step126521⟩, True.intro⟩, True.intro⟩, step126522⟩, True.intro⟩
  decide +kernel

theorem step126523 : Forces 13 101 11 [1,3,0,6,7,0,5,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126524 : Forces 13 101 11 [1,3,10,6,7,0,5,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step126525 : Forces 13 101 11 [1,3,0,6,7,10,5,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290991 : Forces 13 101 13 [1,3,0,6,7,0,5,10,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step290992 : Forces 13 101 13 [1,3,12,6,7,0,5,10,0,8,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step290993 : Forces 13 101 13 [1,3,0,6,7,12,5,10,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step290994 : Forces 13 101 13 [1,3,0,6,7,0,5,10,12,8,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step200787 : Forces 13 101 12 [1,3,0,6,7,0,5,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step290991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290992⟩, True.intro⟩, True.intro⟩, step290993⟩, True.intro⟩, True.intro⟩, step290994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126526 : Forces 13 101 11 [1,3,0,6,7,0,5,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200787
  decide +kernel

theorem step290995 : Forces 13 101 13 [1,3,0,6,7,0,5,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step290996 : Forces 13 101 13 [1,3,12,6,7,0,5,0,10,8,9,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step290997 : Forces 13 101 13 [1,3,0,6,7,12,5,0,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step290998 : Forces 13 101 13 [1,3,0,6,7,0,5,12,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step200788 : Forces 13 101 12 [1,3,0,6,7,0,5,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step290995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290996⟩, True.intro⟩, True.intro⟩, step290997⟩, True.intro⟩, step290998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126527 : Forces 13 101 11 [1,3,0,6,7,0,5,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step200788
  decide +kernel

theorem step69423 : Forces 13 101 10 [1,3,0,6,7,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step126523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126524⟩, True.intro⟩, True.intro⟩, step126525⟩, True.intro⟩, step126526⟩, step126527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32502 : Forces 13 101 9 [1,3,0,6,7,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69419⟩, True.intro⟩, True.intro⟩, step69420⟩, True.intro⟩, step69421⟩, step69422⟩, True.intro⟩, step69423⟩, True.intro⟩
  decide +kernel

theorem step69424 : Forces 13 101 10 [1,3,0,6,7,0,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69425 : Forces 13 101 10 [1,3,9,6,7,0,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step200789 : Forces 13 101 12 [1,3,0,6,7,9,5,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200790 : Forces 13 101 12 [1,3,11,6,7,9,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200791 : Forces 13 101 12 [1,3,0,6,7,9,5,11,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step290999 : Forces 13 101 13 [1,3,0,6,7,9,5,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291000 : Forces 13 101 13 [1,3,12,6,7,9,5,0,11,0,8,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step291001 : Forces 13 101 13 [1,3,0,6,7,9,5,12,11,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step291002 : Forces 13 101 13 [1,3,0,6,7,9,5,0,11,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step200792 : Forces 13 101 12 [1,3,0,6,7,9,5,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step290999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291001⟩, True.intro⟩, step291002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200793 : Forces 13 101 12 [1,3,0,6,7,9,5,0,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step126528 : Forces 13 101 11 [1,3,0,6,7,9,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step200789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200791⟩, step200792⟩, step200793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69426 : Forces 13 101 10 [1,3,0,6,7,9,5,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126528
  decide +kernel

theorem step200794 : Forces 13 101 12 [1,3,0,6,7,0,5,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200795 : Forces 13 101 12 [1,3,11,6,7,0,5,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step291003 : Forces 13 101 13 [1,3,0,6,7,11,5,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291004 : Forces 13 101 13 [1,3,12,6,7,11,5,9,0,0,8,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step291005 : Forces 13 101 13 [1,3,0,6,7,11,5,9,12,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step436599 : Forces 13 101 16 [1,3,0,6,7,11,5,9,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436600 : Forces 13 101 16 [1,3,15,6,7,11,5,9,0,12,8,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step436601 : Forces 13 101 16 [1,3,0,6,7,11,5,9,15,12,8,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step414635 : Forces 13 101 15 [1,3,0,6,7,11,5,9,0,12,8,2] [] Required := by
  refine splitGap ?_ step436599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370113 : Forces 13 101 14 [1,3,0,6,7,11,5,9,0,12,8,2] [] Required := by
  refine advance 6 8 ?_ step414635
  decide +kernel

theorem step291006 : Forces 13 101 13 [1,3,0,6,7,11,5,9,0,12,8,2] [] Required := by
  refine advance 3 5 ?_ step370113
  decide +kernel

theorem step200796 : Forces 13 101 12 [1,3,0,6,7,11,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step291003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291005⟩, step291006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291007 : Forces 13 101 13 [1,3,0,6,7,0,5,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291008 : Forces 13 101 13 [1,3,12,6,7,0,5,9,11,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step291009 : Forces 13 101 13 [1,3,0,6,7,12,5,9,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step291010 : Forces 13 101 13 [1,3,0,6,7,0,5,9,11,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step200797 : Forces 13 101 12 [1,3,0,6,7,0,5,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step291007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291008⟩, True.intro⟩, True.intro⟩, step291009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291011 : Forces 13 101 13 [1,3,0,6,7,0,5,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291012 : Forces 13 101 13 [1,3,12,6,7,0,5,9,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291013 : Forces 13 101 13 [1,3,0,6,7,12,5,9,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step291014 : Forces 13 101 13 [1,3,0,6,7,0,5,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200798 : Forces 13 101 12 [1,3,0,6,7,0,5,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step291011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291012⟩, True.intro⟩, True.intro⟩, step291013⟩, True.intro⟩, True.intro⟩, step291014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126529 : Forces 13 101 11 [1,3,0,6,7,0,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step200794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200795⟩, True.intro⟩, True.intro⟩, step200796⟩, True.intro⟩, True.intro⟩, step200797⟩, step200798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69427 : Forces 13 101 10 [1,3,0,6,7,0,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126529
  decide +kernel

theorem step200799 : Forces 13 101 12 [1,3,0,6,7,0,5,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200800 : Forces 13 101 12 [1,3,11,6,7,0,5,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step291015 : Forces 13 101 13 [1,3,0,6,7,11,5,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291016 : Forces 13 101 13 [1,3,12,6,7,11,5,0,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step414636 : Forces 13 101 15 [1,3,0,6,7,11,5,12,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414637 : Forces 13 101 15 [1,3,14,6,7,11,5,12,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step414638 : Forces 13 101 15 [1,3,0,6,7,11,5,12,9,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step370114 : Forces 13 101 14 [1,3,0,6,7,11,5,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step414636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291017 : Forces 13 101 13 [1,3,0,6,7,11,5,12,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step370114
  decide +kernel

theorem step291018 : Forces 13 101 13 [1,3,0,6,7,11,5,0,9,12,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step200801 : Forces 13 101 12 [1,3,0,6,7,11,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step291015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291017⟩, True.intro⟩, step291018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291019 : Forces 13 101 13 [1,3,0,6,7,0,5,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291020 : Forces 13 101 13 [1,3,12,6,7,0,5,11,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step291021 : Forces 13 101 13 [1,3,0,6,7,12,5,11,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step291022 : Forces 13 101 13 [1,3,0,6,7,0,5,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step200802 : Forces 13 101 12 [1,3,0,6,7,0,5,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step291019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291020⟩, True.intro⟩, True.intro⟩, step291021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291023 : Forces 13 101 13 [1,3,0,6,7,0,5,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291024 : Forces 13 101 13 [1,3,12,6,7,0,5,0,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step291025 : Forces 13 101 13 [1,3,0,6,7,12,5,0,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step291026 : Forces 13 101 13 [1,3,0,6,7,0,5,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200803 : Forces 13 101 12 [1,3,0,6,7,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step291023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291024⟩, True.intro⟩, True.intro⟩, step291025⟩, True.intro⟩, step291026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126530 : Forces 13 101 11 [1,3,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step200799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200800⟩, True.intro⟩, True.intro⟩, step200801⟩, True.intro⟩, step200802⟩, True.intro⟩, step200803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69428 : Forces 13 101 10 [1,3,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126530
  decide +kernel

theorem step200804 : Forces 13 101 12 [1,3,0,6,7,0,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200805 : Forces 13 101 12 [1,3,11,6,7,0,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step291027 : Forces 13 101 13 [1,3,0,6,7,11,5,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step291028 : Forces 13 101 13 [1,3,12,6,7,11,5,0,0,9,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step291029 : Forces 13 101 13 [1,3,0,6,7,11,5,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step291030 : Forces 13 101 13 [1,3,0,6,7,11,5,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step200806 : Forces 13 101 12 [1,3,0,6,7,11,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step291027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291029⟩, step291030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291031 : Forces 13 101 13 [1,3,0,6,7,0,5,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291032 : Forces 13 101 13 [1,3,12,6,7,0,5,11,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291033 : Forces 13 101 13 [1,3,0,6,7,12,5,11,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414639 : Forces 13 101 15 [1,3,0,6,7,0,5,11,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414640 : Forces 13 101 15 [1,3,14,6,7,0,5,11,12,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414641 : Forces 13 101 15 [1,3,0,6,7,14,5,11,12,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step370115 : Forces 13 101 14 [1,3,0,6,7,0,5,11,12,9,8,2] [] Required := by
  refine splitGap ?_ step414639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414640⟩, True.intro⟩, True.intro⟩, step414641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291034 : Forces 13 101 13 [1,3,0,6,7,0,5,11,12,9,8,2] [] Required := by
  refine advance 3 5 ?_ step370115
  decide +kernel

theorem step200807 : Forces 13 101 12 [1,3,0,6,7,0,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step291031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291032⟩, True.intro⟩, True.intro⟩, step291033⟩, True.intro⟩, True.intro⟩, step291034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291035 : Forces 13 101 13 [1,3,0,6,7,0,5,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291036 : Forces 13 101 13 [1,3,12,6,7,0,5,0,11,9,8,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step291037 : Forces 13 101 13 [1,3,0,6,7,12,5,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step291038 : Forces 13 101 13 [1,3,0,6,7,0,5,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step200808 : Forces 13 101 12 [1,3,0,6,7,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step291035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291036⟩, True.intro⟩, True.intro⟩, step291037⟩, True.intro⟩, step291038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126531 : Forces 13 101 11 [1,3,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step200804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200805⟩, True.intro⟩, True.intro⟩, step200806⟩, True.intro⟩, step200807⟩, step200808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69429 : Forces 13 101 10 [1,3,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126531
  decide +kernel

theorem step32503 : Forces 13 101 9 [1,3,0,6,7,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69425⟩, True.intro⟩, True.intro⟩, step69426⟩, True.intro⟩, step69427⟩, step69428⟩, step69429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14517 : Forces 13 101 8 [1,3,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32498⟩, True.intro⟩, True.intro⟩, step32499⟩, True.intro⟩, step32500⟩, step32501⟩, step32502⟩, step32503⟩, True.intro⟩
  decide +kernel

end Pure13L101
