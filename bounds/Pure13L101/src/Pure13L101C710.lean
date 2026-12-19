import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65852 : Forces 13 101 10 [1,6,8,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step120854 : Forces 13 101 11 [1,6,8,9,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step120855 : Forces 13 101 11 [1,6,8,9,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step120856 : Forces 13 101 11 [1,6,8,9,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step120857 : Forces 13 101 11 [1,6,8,9,0,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step192525 : Forces 13 101 12 [1,6,8,9,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step280834 : Forces 13 101 13 [1,6,8,9,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step280835 : Forces 13 101 13 [1,6,8,9,11,12,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step364212 : Forces 13 101 14 [1,6,8,9,11,0,4,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364213 : Forces 13 101 14 [1,6,8,9,11,13,4,12,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step364214 : Forces 13 101 14 [1,6,8,9,11,0,4,12,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step280836 : Forces 13 101 13 [1,6,8,9,11,0,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step364212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280837 : Forces 13 101 13 [1,6,8,9,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192526 : Forces 13 101 12 [1,6,8,9,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280835⟩, True.intro⟩, step280836⟩, True.intro⟩, step280837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192527 : Forces 13 101 12 [1,6,8,9,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192528 : Forces 13 101 12 [1,6,8,9,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step192529 : Forces 13 101 12 [1,6,8,9,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step120858 : Forces 13 101 11 [1,6,8,9,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192526⟩, step192527⟩, True.intro⟩, step192528⟩, True.intro⟩, step192529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120859 : Forces 13 101 11 [1,6,8,9,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65853 : Forces 13 101 10 [1,6,8,9,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120855⟩, step120856⟩, True.intro⟩, step120857⟩, step120858⟩, step120859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120860 : Forces 13 101 11 [1,6,8,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step192530 : Forces 13 101 12 [1,6,8,10,9,0,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step192531 : Forces 13 101 12 [1,6,8,10,9,11,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192532 : Forces 13 101 12 [1,6,8,10,9,0,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step192533 : Forces 13 101 12 [1,6,8,10,9,0,4,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step192534 : Forces 13 101 12 [1,6,8,10,9,0,4,0,0,11,2,3] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step120861 : Forces 13 101 11 [1,6,8,10,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192531⟩, True.intro⟩, step192532⟩, step192533⟩, step192534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120862 : Forces 13 101 11 [1,6,8,0,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step120863 : Forces 13 101 11 [1,6,8,0,9,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step192535 : Forces 13 101 12 [1,6,8,0,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step280838 : Forces 13 101 13 [1,6,8,11,9,0,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step280839 : Forces 13 101 13 [1,6,8,11,9,12,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step280840 : Forces 13 101 13 [1,6,8,11,9,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step280841 : Forces 13 101 13 [1,6,8,11,9,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192536 : Forces 13 101 12 [1,6,8,11,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280839⟩, True.intro⟩, step280840⟩, True.intro⟩, step280841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192537 : Forces 13 101 12 [1,6,8,0,9,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192538 : Forces 13 101 12 [1,6,8,0,9,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step192539 : Forces 13 101 12 [1,6,8,0,9,0,4,0,10,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step120864 : Forces 13 101 11 [1,6,8,0,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192536⟩, True.intro⟩, step192537⟩, True.intro⟩, step192538⟩, True.intro⟩, step192539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120865 : Forces 13 101 11 [1,6,8,0,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65854 : Forces 13 101 10 [1,6,8,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120861⟩, True.intro⟩, step120862⟩, True.intro⟩, step120863⟩, step120864⟩, step120865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120866 : Forces 13 101 11 [1,6,8,0,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step192540 : Forces 13 101 12 [1,6,8,10,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step192541 : Forces 13 101 12 [1,6,8,10,11,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step192542 : Forces 13 101 12 [1,6,8,10,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step280842 : Forces 13 101 13 [1,6,8,10,0,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280843 : Forces 13 101 13 [1,6,8,10,12,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step280844 : Forces 13 101 13 [1,6,8,10,0,9,4,12,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step280845 : Forces 13 101 13 [1,6,8,10,0,9,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192543 : Forces 13 101 12 [1,6,8,10,0,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280843⟩, True.intro⟩, True.intro⟩, step280844⟩, True.intro⟩, step280845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192544 : Forces 13 101 12 [1,6,8,10,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120867 : Forces 13 101 11 [1,6,8,10,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192541⟩, True.intro⟩, True.intro⟩, step192542⟩, step192543⟩, step192544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192545 : Forces 13 101 12 [1,6,8,0,10,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step192546 : Forces 13 101 12 [1,6,8,11,10,9,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step192547 : Forces 13 101 12 [1,6,8,0,10,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step280846 : Forces 13 101 13 [1,6,8,0,10,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step445689 : Forces 13 101 17 [1,6,8,12,10,9,4,0,11,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445690 : Forces 13 101 17 [1,6,8,12,10,9,4,16,11,0,2,3] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step445691 : Forces 13 101 17 [1,6,8,12,10,9,4,0,11,16,2,3] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step435629 : Forces 13 101 16 [1,6,8,12,10,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step445689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445690⟩, True.intro⟩, step445691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411745 : Forces 13 101 15 [1,6,8,12,10,9,4,0,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435629
  decide +kernel

theorem step364215 : Forces 13 101 14 [1,6,8,12,10,9,4,0,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411745
  decide +kernel

theorem step280847 : Forces 13 101 13 [1,6,8,12,10,9,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364215
  decide +kernel

theorem step280848 : Forces 13 101 13 [1,6,8,0,10,9,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step280849 : Forces 13 101 13 [1,6,8,0,10,9,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192548 : Forces 13 101 12 [1,6,8,0,10,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280848⟩, True.intro⟩, step280849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192549 : Forces 13 101 12 [1,6,8,0,10,9,4,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120868 : Forces 13 101 11 [1,6,8,0,10,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192547⟩, step192548⟩, step192549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120869 : Forces 13 101 11 [1,6,8,0,0,9,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step192550 : Forces 13 101 12 [1,6,8,0,0,9,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step280850 : Forces 13 101 13 [1,6,8,11,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280851 : Forces 13 101 13 [1,6,8,11,12,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step280852 : Forces 13 101 13 [1,6,8,11,0,9,4,12,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step280853 : Forces 13 101 13 [1,6,8,11,0,9,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192551 : Forces 13 101 12 [1,6,8,11,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280851⟩, True.intro⟩, True.intro⟩, step280852⟩, True.intro⟩, step280853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280854 : Forces 13 101 13 [1,6,8,0,11,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step280855 : Forces 13 101 13 [1,6,8,12,11,9,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step280856 : Forces 13 101 13 [1,6,8,0,11,9,4,12,10,0,2,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step280857 : Forces 13 101 13 [1,6,8,0,11,9,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192552 : Forces 13 101 12 [1,6,8,0,11,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280856⟩, True.intro⟩, step280857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192553 : Forces 13 101 12 [1,6,8,0,0,9,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step192554 : Forces 13 101 12 [1,6,8,0,0,9,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120870 : Forces 13 101 11 [1,6,8,0,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192551⟩, step192552⟩, True.intro⟩, True.intro⟩, step192553⟩, True.intro⟩, step192554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120871 : Forces 13 101 11 [1,6,8,0,0,9,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65855 : Forces 13 101 10 [1,6,8,0,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120867⟩, step120868⟩, True.intro⟩, True.intro⟩, step120869⟩, step120870⟩, step120871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120872 : Forces 13 101 11 [1,6,8,0,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step192555 : Forces 13 101 12 [1,6,8,10,0,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step280858 : Forces 13 101 13 [1,6,8,10,11,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step280859 : Forces 13 101 13 [1,6,8,10,11,12,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step280860 : Forces 13 101 13 [1,6,8,10,11,0,4,9,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step280861 : Forces 13 101 13 [1,6,8,10,11,0,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192556 : Forces 13 101 12 [1,6,8,10,11,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280859⟩, True.intro⟩, True.intro⟩, step280860⟩, step280861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192557 : Forces 13 101 12 [1,6,8,10,0,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step192558 : Forces 13 101 12 [1,6,8,10,0,0,4,9,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step192559 : Forces 13 101 12 [1,6,8,10,0,0,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120873 : Forces 13 101 11 [1,6,8,10,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192556⟩, step192557⟩, True.intro⟩, True.intro⟩, step192558⟩, step192559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192560 : Forces 13 101 12 [1,6,8,0,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step280862 : Forces 13 101 13 [1,6,8,11,10,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step280863 : Forces 13 101 13 [1,6,8,11,10,12,4,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step280864 : Forces 13 101 13 [1,6,8,11,10,0,4,9,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step280865 : Forces 13 101 13 [1,6,8,11,10,0,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192561 : Forces 13 101 12 [1,6,8,11,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280863⟩, True.intro⟩, True.intro⟩, step280864⟩, step280865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192562 : Forces 13 101 12 [1,6,8,0,10,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step280866 : Forces 13 101 13 [1,6,8,0,10,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step280867 : Forces 13 101 13 [1,6,8,12,10,0,4,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step280868 : Forces 13 101 13 [1,6,8,0,10,12,4,9,11,0,2,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step280869 : Forces 13 101 13 [1,6,8,0,10,0,4,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192563 : Forces 13 101 12 [1,6,8,0,10,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step280866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280867⟩, True.intro⟩, step280868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192564 : Forces 13 101 12 [1,6,8,0,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120874 : Forces 13 101 11 [1,6,8,0,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192561⟩, True.intro⟩, step192562⟩, True.intro⟩, True.intro⟩, step192563⟩, step192564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120875 : Forces 13 101 11 [1,6,8,0,0,10,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step192565 : Forces 13 101 12 [1,6,8,0,0,0,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step192566 : Forces 13 101 12 [1,6,8,11,0,0,4,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step280870 : Forces 13 101 13 [1,6,8,0,11,0,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step280871 : Forces 13 101 13 [1,6,8,12,11,0,4,9,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step280872 : Forces 13 101 13 [1,6,8,0,11,12,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step280873 : Forces 13 101 13 [1,6,8,0,11,0,4,9,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192567 : Forces 13 101 12 [1,6,8,0,11,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step280870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280871⟩, True.intro⟩, step280872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192568 : Forces 13 101 12 [1,6,8,0,0,11,4,9,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192569 : Forces 13 101 12 [1,6,8,0,0,0,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120876 : Forces 13 101 11 [1,6,8,0,0,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step192565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192566⟩, step192567⟩, step192568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120877 : Forces 13 101 11 [1,6,8,0,0,0,4,9,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65856 : Forces 13 101 10 [1,6,8,0,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120873⟩, step120874⟩, step120875⟩, True.intro⟩, True.intro⟩, step120876⟩, step120877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120878 : Forces 13 101 11 [1,6,8,0,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step192570 : Forces 13 101 12 [1,6,8,10,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step280874 : Forces 13 101 13 [1,6,8,10,11,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step364216 : Forces 13 101 14 [1,6,8,10,11,12,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364217 : Forces 13 101 14 [1,6,8,10,11,12,4,13,9,0,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step364218 : Forces 13 101 14 [1,6,8,10,11,12,4,0,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step280875 : Forces 13 101 13 [1,6,8,10,11,12,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364217⟩, True.intro⟩, step364218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280876 : Forces 13 101 13 [1,6,8,10,11,0,4,12,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step280877 : Forces 13 101 13 [1,6,8,10,11,0,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192571 : Forces 13 101 12 [1,6,8,10,11,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280875⟩, True.intro⟩, step280876⟩, True.intro⟩, step280877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192572 : Forces 13 101 12 [1,6,8,10,0,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192573 : Forces 13 101 12 [1,6,8,10,0,0,4,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step192574 : Forces 13 101 12 [1,6,8,10,0,0,4,0,9,11,2,3] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step120879 : Forces 13 101 11 [1,6,8,10,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192571⟩, step192572⟩, True.intro⟩, step192573⟩, True.intro⟩, step192574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192575 : Forces 13 101 12 [1,6,8,0,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step280878 : Forces 13 101 13 [1,6,8,11,10,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step280879 : Forces 13 101 13 [1,6,8,11,10,12,4,0,9,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step280880 : Forces 13 101 13 [1,6,8,11,10,0,4,12,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step280881 : Forces 13 101 13 [1,6,8,11,10,0,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step192576 : Forces 13 101 12 [1,6,8,11,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280879⟩, True.intro⟩, step280880⟩, True.intro⟩, step280881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192577 : Forces 13 101 12 [1,6,8,0,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step192578 : Forces 13 101 12 [1,6,8,0,10,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step192579 : Forces 13 101 12 [1,6,8,0,10,0,4,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step120880 : Forces 13 101 11 [1,6,8,0,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192576⟩, True.intro⟩, step192577⟩, True.intro⟩, step192578⟩, True.intro⟩, step192579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120881 : Forces 13 101 11 [1,6,8,0,0,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step120882 : Forces 13 101 11 [1,6,8,0,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step120883 : Forces 13 101 11 [1,6,8,0,0,0,4,0,9,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65857 : Forces 13 101 10 [1,6,8,0,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120879⟩, step120880⟩, step120881⟩, True.intro⟩, step120882⟩, True.intro⟩, step120883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65858 : Forces 13 101 10 [1,6,8,0,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step31102 : Forces 13 101 9 [1,6,8,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65853⟩, step65854⟩, step65855⟩, True.intro⟩, step65856⟩, step65857⟩, step65858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65859 : Forces 13 101 10 [1,6,0,8,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step120884 : Forces 13 101 11 [1,6,9,8,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step120885 : Forces 13 101 11 [1,6,9,8,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step192580 : Forces 13 101 12 [1,6,9,8,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step192581 : Forces 13 101 12 [1,6,9,8,11,10,4,0,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb29928389418420a),(1,p 0x6574c841c420c)] ?_
  decide +kernel

theorem step192582 : Forces 13 101 12 [1,6,9,8,0,10,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step280882 : Forces 13 101 13 [1,6,9,8,0,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280883 : Forces 13 101 13 [1,6,9,8,12,10,4,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step280884 : Forces 13 101 13 [1,6,9,8,0,10,4,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step280885 : Forces 13 101 13 [1,6,9,8,0,10,4,0,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192583 : Forces 13 101 12 [1,6,9,8,0,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280883⟩, True.intro⟩, True.intro⟩, step280884⟩, True.intro⟩, step280885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192584 : Forces 13 101 12 [1,6,9,8,0,10,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120886 : Forces 13 101 11 [1,6,9,8,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192581⟩, True.intro⟩, True.intro⟩, step192582⟩, step192583⟩, step192584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192585 : Forces 13 101 12 [1,6,9,8,0,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step280886 : Forces 13 101 13 [1,6,9,8,11,0,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step280887 : Forces 13 101 13 [1,6,9,8,11,12,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step364219 : Forces 13 101 14 [1,6,9,8,11,0,4,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364220 : Forces 13 101 14 [1,6,9,8,11,13,4,10,12,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step364221 : Forces 13 101 14 [1,6,9,8,11,0,4,10,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step280888 : Forces 13 101 13 [1,6,9,8,11,0,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step364219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280889 : Forces 13 101 13 [1,6,9,8,11,0,4,10,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192586 : Forces 13 101 12 [1,6,9,8,11,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step280886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280887⟩, True.intro⟩, True.intro⟩, step280888⟩, step280889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192587 : Forces 13 101 12 [1,6,9,8,0,11,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step280890 : Forces 13 101 13 [1,6,9,8,0,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step364222 : Forces 13 101 14 [1,6,9,8,12,0,4,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364223 : Forces 13 101 14 [1,6,9,8,12,13,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step364224 : Forces 13 101 14 [1,6,9,8,12,0,4,10,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step280891 : Forces 13 101 13 [1,6,9,8,12,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step364222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280892 : Forces 13 101 13 [1,6,9,8,0,12,4,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step280893 : Forces 13 101 13 [1,6,9,8,0,0,4,10,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192588 : Forces 13 101 12 [1,6,9,8,0,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step280890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280891⟩, step280892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192589 : Forces 13 101 12 [1,6,9,8,0,0,4,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120887 : Forces 13 101 11 [1,6,9,8,0,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192586⟩, step192587⟩, True.intro⟩, True.intro⟩, step192588⟩, step192589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192590 : Forces 13 101 12 [1,6,9,8,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step280894 : Forces 13 101 13 [1,6,9,8,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step280895 : Forces 13 101 13 [1,6,9,8,11,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step280896 : Forces 13 101 13 [1,6,9,8,11,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step280897 : Forces 13 101 13 [1,6,9,8,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step192591 : Forces 13 101 12 [1,6,9,8,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280895⟩, True.intro⟩, step280896⟩, True.intro⟩, step280897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192592 : Forces 13 101 12 [1,6,9,8,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192593 : Forces 13 101 12 [1,6,9,8,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step192594 : Forces 13 101 12 [1,6,9,8,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120888 : Forces 13 101 11 [1,6,9,8,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192591⟩, step192592⟩, True.intro⟩, step192593⟩, True.intro⟩, step192594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120889 : Forces 13 101 11 [1,6,9,8,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65860 : Forces 13 101 10 [1,6,9,8,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120885⟩, step120886⟩, True.intro⟩, step120887⟩, step120888⟩, step120889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120890 : Forces 13 101 11 [1,6,0,8,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step120891 : Forces 13 101 11 [1,6,10,8,9,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step192595 : Forces 13 101 12 [1,6,0,8,9,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192596 : Forces 13 101 12 [1,6,11,8,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step280898 : Forces 13 101 13 [1,6,0,8,9,10,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280899 : Forces 13 101 13 [1,6,12,8,9,10,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step280900 : Forces 13 101 13 [1,6,0,8,9,10,4,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step280901 : Forces 13 101 13 [1,6,0,8,9,10,4,11,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192597 : Forces 13 101 12 [1,6,0,8,9,10,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280900⟩, step280901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280902 : Forces 13 101 13 [1,6,0,8,9,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280903 : Forces 13 101 13 [1,6,12,8,9,10,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step280904 : Forces 13 101 13 [1,6,0,8,9,10,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step280905 : Forces 13 101 13 [1,6,0,8,9,10,4,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192598 : Forces 13 101 12 [1,6,0,8,9,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280904⟩, True.intro⟩, step280905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280906 : Forces 13 101 13 [1,6,0,8,9,10,4,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step280907 : Forces 13 101 13 [1,6,12,8,9,10,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step280908 : Forces 13 101 13 [1,6,0,8,9,10,4,12,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step280909 : Forces 13 101 13 [1,6,0,8,9,10,4,0,12,11,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step192599 : Forces 13 101 12 [1,6,0,8,9,10,4,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step280906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280908⟩, step280909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120892 : Forces 13 101 11 [1,6,0,8,9,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192597⟩, step192598⟩, step192599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192600 : Forces 13 101 12 [1,6,0,8,9,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step192601 : Forces 13 101 12 [1,6,11,8,9,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step280910 : Forces 13 101 13 [1,6,0,8,9,11,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280911 : Forces 13 101 13 [1,6,12,8,9,11,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step364225 : Forces 13 101 14 [1,6,0,8,9,11,4,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364226 : Forces 13 101 14 [1,6,13,8,9,11,4,10,12,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step364227 : Forces 13 101 14 [1,6,0,8,9,11,4,10,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280912 : Forces 13 101 13 [1,6,0,8,9,11,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step364225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280913 : Forces 13 101 13 [1,6,0,8,9,11,4,10,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192602 : Forces 13 101 12 [1,6,0,8,9,11,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step280910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280912⟩, step280913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280914 : Forces 13 101 13 [1,6,0,8,9,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step364228 : Forces 13 101 14 [1,6,12,8,9,0,4,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364229 : Forces 13 101 14 [1,6,12,8,9,13,4,10,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step364230 : Forces 13 101 14 [1,6,12,8,9,0,4,10,11,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280915 : Forces 13 101 13 [1,6,12,8,9,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step364228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280916 : Forces 13 101 13 [1,6,0,8,9,12,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280917 : Forces 13 101 13 [1,6,0,8,9,0,4,10,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192603 : Forces 13 101 12 [1,6,0,8,9,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step280914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280915⟩, True.intro⟩, True.intro⟩, step280916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280918 : Forces 13 101 13 [1,6,0,8,9,0,4,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step280919 : Forces 13 101 13 [1,6,12,8,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step280920 : Forces 13 101 13 [1,6,0,8,9,12,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step280921 : Forces 13 101 13 [1,6,0,8,9,0,4,10,12,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step192604 : Forces 13 101 12 [1,6,0,8,9,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step280918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280919⟩, True.intro⟩, True.intro⟩, step280920⟩, True.intro⟩, True.intro⟩, step280921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120893 : Forces 13 101 11 [1,6,0,8,9,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192601⟩, True.intro⟩, True.intro⟩, step192602⟩, True.intro⟩, True.intro⟩, step192603⟩, step192604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192605 : Forces 13 101 12 [1,6,0,8,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192606 : Forces 13 101 12 [1,6,11,8,9,0,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step280922 : Forces 13 101 13 [1,6,0,8,9,11,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280923 : Forces 13 101 13 [1,6,12,8,9,11,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step364231 : Forces 13 101 14 [1,6,0,8,9,11,4,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364232 : Forces 13 101 14 [1,6,13,8,9,11,4,12,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step364233 : Forces 13 101 14 [1,6,0,8,9,11,4,12,10,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280924 : Forces 13 101 13 [1,6,0,8,9,11,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step364231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280925 : Forces 13 101 13 [1,6,0,8,9,11,4,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192607 : Forces 13 101 12 [1,6,0,8,9,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280924⟩, True.intro⟩, step280925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280926 : Forces 13 101 13 [1,6,0,8,9,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step364234 : Forces 13 101 14 [1,6,12,8,9,0,4,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step364235 : Forces 13 101 14 [1,6,12,8,9,13,4,11,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step364236 : Forces 13 101 14 [1,6,12,8,9,0,4,11,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280927 : Forces 13 101 13 [1,6,12,8,9,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step364234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280928 : Forces 13 101 13 [1,6,0,8,9,12,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280929 : Forces 13 101 13 [1,6,0,8,9,0,4,11,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192608 : Forces 13 101 12 [1,6,0,8,9,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step280926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280927⟩, True.intro⟩, True.intro⟩, step280928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280930 : Forces 13 101 13 [1,6,0,8,9,0,4,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step280931 : Forces 13 101 13 [1,6,12,8,9,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step280932 : Forces 13 101 13 [1,6,0,8,9,12,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step280933 : Forces 13 101 13 [1,6,0,8,9,0,4,12,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192609 : Forces 13 101 12 [1,6,0,8,9,0,4,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step280930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280931⟩, True.intro⟩, True.intro⟩, step280932⟩, True.intro⟩, step280933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120894 : Forces 13 101 11 [1,6,0,8,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192606⟩, True.intro⟩, True.intro⟩, step192607⟩, True.intro⟩, step192608⟩, True.intro⟩, step192609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192610 : Forces 13 101 12 [1,6,0,8,9,0,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192611 : Forces 13 101 12 [1,6,11,8,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step192612 : Forces 13 101 12 [1,6,0,8,9,11,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192613 : Forces 13 101 12 [1,6,0,8,9,0,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step364237 : Forces 13 101 14 [1,6,0,8,9,0,4,0,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364238 : Forces 13 101 14 [1,6,13,8,9,0,4,0,11,10,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step364239 : Forces 13 101 14 [1,6,0,8,9,13,4,0,11,10,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step364240 : Forces 13 101 14 [1,6,0,8,9,0,4,13,11,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step280934 : Forces 13 101 13 [1,6,0,8,9,0,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step364237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364238⟩, True.intro⟩, True.intro⟩, step364239⟩, True.intro⟩, step364240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192614 : Forces 13 101 12 [1,6,0,8,9,0,4,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step280934
  decide +kernel

theorem step120895 : Forces 13 101 11 [1,6,0,8,9,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step192610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192611⟩, True.intro⟩, True.intro⟩, step192612⟩, True.intro⟩, step192613⟩, step192614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65861 : Forces 13 101 10 [1,6,0,8,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120891⟩, True.intro⟩, True.intro⟩, step120892⟩, True.intro⟩, step120893⟩, step120894⟩, step120895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120896 : Forces 13 101 11 [1,6,0,8,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step192615 : Forces 13 101 12 [1,6,10,8,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step192616 : Forces 13 101 12 [1,6,10,8,11,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step192617 : Forces 13 101 12 [1,6,10,8,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step280935 : Forces 13 101 13 [1,6,10,8,0,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280936 : Forces 13 101 13 [1,6,10,8,12,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step280937 : Forces 13 101 13 [1,6,10,8,0,9,4,12,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step280938 : Forces 13 101 13 [1,6,10,8,0,9,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192618 : Forces 13 101 12 [1,6,10,8,0,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280936⟩, True.intro⟩, True.intro⟩, step280937⟩, True.intro⟩, step280938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192619 : Forces 13 101 12 [1,6,10,8,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120897 : Forces 13 101 11 [1,6,10,8,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192616⟩, True.intro⟩, True.intro⟩, step192617⟩, step192618⟩, step192619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192620 : Forces 13 101 12 [1,6,0,8,10,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192621 : Forces 13 101 12 [1,6,11,8,10,9,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step280939 : Forces 13 101 13 [1,6,0,8,10,9,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280940 : Forces 13 101 13 [1,6,12,8,10,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step280941 : Forces 13 101 13 [1,6,0,8,10,9,4,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step280942 : Forces 13 101 13 [1,6,0,8,10,9,4,11,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step192622 : Forces 13 101 12 [1,6,0,8,10,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280941⟩, step280942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280943 : Forces 13 101 13 [1,6,0,8,10,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280944 : Forces 13 101 13 [1,6,12,8,10,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step280945 : Forces 13 101 13 [1,6,0,8,10,9,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step280946 : Forces 13 101 13 [1,6,0,8,10,9,4,0,11,12,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step192623 : Forces 13 101 12 [1,6,0,8,10,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280945⟩, True.intro⟩, step280946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192624 : Forces 13 101 12 [1,6,0,8,10,9,4,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120898 : Forces 13 101 11 [1,6,0,8,10,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192622⟩, step192623⟩, step192624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192625 : Forces 13 101 12 [1,6,0,8,0,9,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280947 : Forces 13 101 13 [1,6,11,8,0,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step280948 : Forces 13 101 13 [1,6,11,8,12,9,4,10,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step280949 : Forces 13 101 13 [1,6,11,8,0,9,4,10,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step280950 : Forces 13 101 13 [1,6,11,8,0,9,4,10,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192626 : Forces 13 101 12 [1,6,11,8,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step280947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280949⟩, step280950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280951 : Forces 13 101 13 [1,6,0,8,11,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280952 : Forces 13 101 13 [1,6,12,8,11,9,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step435630 : Forces 13 101 16 [1,6,0,8,11,9,4,10,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435631 : Forces 13 101 16 [1,6,15,8,11,9,4,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step435632 : Forces 13 101 16 [1,6,0,8,11,9,4,10,12,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step411746 : Forces 13 101 15 [1,6,0,8,11,9,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step435630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364241 : Forces 13 101 14 [1,6,0,8,11,9,4,10,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411746
  decide +kernel

theorem step280953 : Forces 13 101 13 [1,6,0,8,11,9,4,10,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364241
  decide +kernel

theorem step280954 : Forces 13 101 13 [1,6,0,8,11,9,4,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192627 : Forces 13 101 12 [1,6,0,8,11,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step280951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280953⟩, step280954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280955 : Forces 13 101 13 [1,6,0,8,0,9,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step435633 : Forces 13 101 16 [1,6,12,8,0,9,4,10,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435634 : Forces 13 101 16 [1,6,12,8,15,9,4,10,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step435635 : Forces 13 101 16 [1,6,12,8,0,9,4,10,11,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step411747 : Forces 13 101 15 [1,6,12,8,0,9,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step435633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364242 : Forces 13 101 14 [1,6,12,8,0,9,4,10,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411747
  decide +kernel

theorem step280956 : Forces 13 101 13 [1,6,12,8,0,9,4,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364242
  decide +kernel

theorem step280957 : Forces 13 101 13 [1,6,0,8,12,9,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280958 : Forces 13 101 13 [1,6,0,8,0,9,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192628 : Forces 13 101 12 [1,6,0,8,0,9,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step280955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280956⟩, True.intro⟩, step280957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192629 : Forces 13 101 12 [1,6,0,8,0,9,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120899 : Forces 13 101 11 [1,6,0,8,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192626⟩, True.intro⟩, step192627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192628⟩, step192629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192630 : Forces 13 101 12 [1,6,0,8,0,9,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step280959 : Forces 13 101 13 [1,6,11,8,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step280960 : Forces 13 101 13 [1,6,11,8,12,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step280961 : Forces 13 101 13 [1,6,11,8,0,9,4,12,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step280962 : Forces 13 101 13 [1,6,11,8,0,9,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192631 : Forces 13 101 12 [1,6,11,8,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280960⟩, True.intro⟩, True.intro⟩, step280961⟩, True.intro⟩, step280962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280963 : Forces 13 101 13 [1,6,0,8,11,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step280964 : Forces 13 101 13 [1,6,12,8,11,9,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step411748 : Forces 13 101 15 [1,6,0,8,11,9,4,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411749 : Forces 13 101 15 [1,6,14,8,11,9,4,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411750 : Forces 13 101 15 [1,6,0,8,11,9,4,12,10,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364243 : Forces 13 101 14 [1,6,0,8,11,9,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280965 : Forces 13 101 13 [1,6,0,8,11,9,4,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364243
  decide +kernel

theorem step280966 : Forces 13 101 13 [1,6,0,8,11,9,4,0,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step192632 : Forces 13 101 12 [1,6,0,8,11,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step280963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280965⟩, True.intro⟩, step280966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280967 : Forces 13 101 13 [1,6,0,8,0,9,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411751 : Forces 13 101 15 [1,6,12,8,0,9,4,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411752 : Forces 13 101 15 [1,6,12,8,14,9,4,11,10,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step411753 : Forces 13 101 15 [1,6,12,8,0,9,4,11,10,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364244 : Forces 13 101 14 [1,6,12,8,0,9,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280968 : Forces 13 101 13 [1,6,12,8,0,9,4,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364244
  decide +kernel

theorem step280969 : Forces 13 101 13 [1,6,0,8,12,9,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280970 : Forces 13 101 13 [1,6,0,8,0,9,4,11,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step192633 : Forces 13 101 12 [1,6,0,8,0,9,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step280967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280968⟩, True.intro⟩, step280969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192634 : Forces 13 101 12 [1,6,0,8,0,9,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120900 : Forces 13 101 11 [1,6,0,8,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192631⟩, True.intro⟩, step192632⟩, True.intro⟩, True.intro⟩, step192633⟩, True.intro⟩, step192634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120901 : Forces 13 101 11 [1,6,0,8,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step65862 : Forces 13 101 10 [1,6,0,8,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120897⟩, True.intro⟩, step120898⟩, True.intro⟩, True.intro⟩, step120899⟩, step120900⟩, step120901⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
