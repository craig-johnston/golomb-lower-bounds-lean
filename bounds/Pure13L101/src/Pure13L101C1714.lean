import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43326 : Forces 13 101 9 [1,0,6,0,0,0,7,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step153150 : Forces 13 101 11 [1,8,6,0,0,0,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step234367 : Forces 13 101 12 [1,8,6,10,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step329638 : Forces 13 101 13 [1,8,6,10,11,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394937 : Forces 13 101 14 [1,8,6,10,11,12,7,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394938 : Forces 13 101 14 [1,8,6,10,11,12,7,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step394939 : Forces 13 101 14 [1,8,6,10,11,12,7,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step329639 : Forces 13 101 13 [1,8,6,10,11,12,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394938⟩, True.intro⟩, step394939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329640 : Forces 13 101 13 [1,8,6,10,11,0,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329641 : Forces 13 101 13 [1,8,6,10,11,0,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step234368 : Forces 13 101 12 [1,8,6,10,11,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329639⟩, True.intro⟩, step329640⟩, True.intro⟩, step329641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329642 : Forces 13 101 13 [1,8,6,10,0,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step394940 : Forces 13 101 14 [1,8,6,10,12,11,7,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394941 : Forces 13 101 14 [1,8,6,10,12,11,7,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step394942 : Forces 13 101 14 [1,8,6,10,12,11,7,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329643 : Forces 13 101 13 [1,8,6,10,12,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394941⟩, True.intro⟩, step394942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329644 : Forces 13 101 13 [1,8,6,10,0,11,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329645 : Forces 13 101 13 [1,8,6,10,0,11,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step234369 : Forces 13 101 12 [1,8,6,10,0,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329643⟩, True.intro⟩, True.intro⟩, step329644⟩, True.intro⟩, step329645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234370 : Forces 13 101 12 [1,8,6,10,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234371 : Forces 13 101 12 [1,8,6,10,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153151 : Forces 13 101 11 [1,8,6,10,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234368⟩, step234369⟩, True.intro⟩, step234370⟩, True.intro⟩, step234371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234372 : Forces 13 101 12 [1,8,6,0,10,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329646 : Forces 13 101 13 [1,8,6,11,10,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394943 : Forces 13 101 14 [1,8,6,11,10,12,7,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394944 : Forces 13 101 14 [1,8,6,11,10,12,7,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394945 : Forces 13 101 14 [1,8,6,11,10,12,7,0,4,13,3,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step329647 : Forces 13 101 13 [1,8,6,11,10,12,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394944⟩, True.intro⟩, step394945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394946 : Forces 13 101 14 [1,8,6,11,10,0,7,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394947 : Forces 13 101 14 [1,8,6,11,10,13,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394948 : Forces 13 101 14 [1,8,6,11,10,0,7,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329648 : Forces 13 101 13 [1,8,6,11,10,0,7,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329649 : Forces 13 101 13 [1,8,6,11,10,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234373 : Forces 13 101 12 [1,8,6,11,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329647⟩, True.intro⟩, step329648⟩, True.intro⟩, step329649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329650 : Forces 13 101 13 [1,8,6,0,10,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329651 : Forces 13 101 13 [1,8,6,12,10,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step394949 : Forces 13 101 14 [1,8,6,0,10,11,7,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394950 : Forces 13 101 14 [1,8,6,13,10,11,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step394951 : Forces 13 101 14 [1,8,6,0,10,11,7,12,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329652 : Forces 13 101 13 [1,8,6,0,10,11,7,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329653 : Forces 13 101 13 [1,8,6,0,10,11,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step234374 : Forces 13 101 12 [1,8,6,0,10,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329652⟩, True.intro⟩, step329653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234375 : Forces 13 101 12 [1,8,6,0,10,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234376 : Forces 13 101 12 [1,8,6,0,10,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153152 : Forces 13 101 11 [1,8,6,0,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234373⟩, True.intro⟩, step234374⟩, True.intro⟩, step234375⟩, True.intro⟩, step234376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234377 : Forces 13 101 12 [1,8,6,0,0,10,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step234378 : Forces 13 101 12 [1,8,6,11,0,10,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step329654 : Forces 13 101 13 [1,8,6,0,11,10,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step394952 : Forces 13 101 14 [1,8,6,12,11,10,7,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394953 : Forces 13 101 14 [1,8,6,12,11,10,7,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step394954 : Forces 13 101 14 [1,8,6,12,11,10,7,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329655 : Forces 13 101 13 [1,8,6,12,11,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394953⟩, True.intro⟩, step394954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394955 : Forces 13 101 14 [1,8,6,0,11,10,7,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394956 : Forces 13 101 14 [1,8,6,13,11,10,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step394957 : Forces 13 101 14 [1,8,6,0,11,10,7,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329656 : Forces 13 101 13 [1,8,6,0,11,10,7,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329657 : Forces 13 101 13 [1,8,6,0,11,10,7,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234379 : Forces 13 101 12 [1,8,6,0,11,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329656⟩, True.intro⟩, step329657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234380 : Forces 13 101 12 [1,8,6,0,0,10,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step234381 : Forces 13 101 12 [1,8,6,0,0,10,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step153153 : Forces 13 101 11 [1,8,6,0,0,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234378⟩, step234379⟩, True.intro⟩, True.intro⟩, step234380⟩, True.intro⟩, step234381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153154 : Forces 13 101 11 [1,8,6,0,0,0,7,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step153155 : Forces 13 101 11 [1,8,6,0,0,0,7,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step90065 : Forces 13 101 10 [1,8,6,0,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153151⟩, step153152⟩, step153153⟩, True.intro⟩, step153154⟩, True.intro⟩, step153155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43327 : Forces 13 101 9 [1,8,6,0,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90065
  decide +kernel

theorem step90066 : Forces 13 101 10 [1,0,6,8,0,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step234382 : Forces 13 101 12 [1,9,6,8,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234383 : Forces 13 101 12 [1,9,6,8,11,0,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step329658 : Forces 13 101 13 [1,9,6,8,0,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329659 : Forces 13 101 13 [1,9,6,8,12,11,7,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step329660 : Forces 13 101 13 [1,9,6,8,0,11,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329661 : Forces 13 101 13 [1,9,6,8,0,11,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234384 : Forces 13 101 12 [1,9,6,8,0,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329659⟩, True.intro⟩, True.intro⟩, step329660⟩, True.intro⟩, step329661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234385 : Forces 13 101 12 [1,9,6,8,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234386 : Forces 13 101 12 [1,9,6,8,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153156 : Forces 13 101 11 [1,9,6,8,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234383⟩, step234384⟩, True.intro⟩, step234385⟩, True.intro⟩, step234386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90067 : Forces 13 101 10 [1,9,6,8,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153156
  decide +kernel

theorem step90068 : Forces 13 101 10 [1,0,6,8,9,0,7,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step90069 : Forces 13 101 10 [1,0,6,8,0,9,7,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153157 : Forces 13 101 11 [1,0,6,8,0,0,7,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step153158 : Forces 13 101 11 [1,10,6,8,0,0,7,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step153159 : Forces 13 101 11 [1,0,6,8,10,0,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step153160 : Forces 13 101 11 [1,0,6,8,0,10,7,9,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step153161 : Forces 13 101 11 [1,0,6,8,0,0,7,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90070 : Forces 13 101 10 [1,0,6,8,0,0,7,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153158⟩, True.intro⟩, True.intro⟩, step153159⟩, step153160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90071 : Forces 13 101 10 [1,0,6,8,0,0,7,0,4,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43328 : Forces 13 101 9 [1,0,6,8,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90067⟩, True.intro⟩, True.intro⟩, step90068⟩, step90069⟩, True.intro⟩, step90070⟩, True.intro⟩, step90071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90072 : Forces 13 101 10 [1,0,6,0,8,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step234387 : Forces 13 101 12 [1,9,6,0,8,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329662 : Forces 13 101 13 [1,9,6,11,8,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329663 : Forces 13 101 13 [1,9,6,11,8,12,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329664 : Forces 13 101 13 [1,9,6,11,8,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329665 : Forces 13 101 13 [1,9,6,11,8,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234388 : Forces 13 101 12 [1,9,6,11,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329663⟩, True.intro⟩, step329664⟩, True.intro⟩, step329665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329666 : Forces 13 101 13 [1,9,6,0,8,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329667 : Forces 13 101 13 [1,9,6,12,8,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step329668 : Forces 13 101 13 [1,9,6,0,8,11,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329669 : Forces 13 101 13 [1,9,6,0,8,11,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234389 : Forces 13 101 12 [1,9,6,0,8,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329668⟩, True.intro⟩, step329669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234390 : Forces 13 101 12 [1,9,6,0,8,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234391 : Forces 13 101 12 [1,9,6,0,8,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153162 : Forces 13 101 11 [1,9,6,0,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234388⟩, True.intro⟩, step234389⟩, True.intro⟩, step234390⟩, True.intro⟩, step234391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90073 : Forces 13 101 10 [1,9,6,0,8,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153162
  decide +kernel

theorem step153163 : Forces 13 101 11 [1,0,6,9,8,0,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step153164 : Forces 13 101 11 [1,10,6,9,8,0,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153165 : Forces 13 101 11 [1,0,6,9,8,10,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step153166 : Forces 13 101 11 [1,0,6,9,8,0,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153167 : Forces 13 101 11 [1,0,6,9,8,0,7,0,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90074 : Forces 13 101 10 [1,0,6,9,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153165⟩, True.intro⟩, step153166⟩, True.intro⟩, step153167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153168 : Forces 13 101 11 [1,0,6,0,8,9,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153169 : Forces 13 101 11 [1,10,6,0,8,9,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153170 : Forces 13 101 11 [1,0,6,10,8,9,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153171 : Forces 13 101 11 [1,0,6,0,8,9,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153172 : Forces 13 101 11 [1,0,6,0,8,9,7,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step90075 : Forces 13 101 10 [1,0,6,0,8,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153169⟩, True.intro⟩, step153170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153171⟩, True.intro⟩, step153172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153173 : Forces 13 101 11 [1,0,6,0,8,0,7,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step153174 : Forces 13 101 11 [1,10,6,0,8,0,7,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step153175 : Forces 13 101 11 [1,0,6,10,8,0,7,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step153176 : Forces 13 101 11 [1,0,6,0,8,10,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153177 : Forces 13 101 11 [1,0,6,0,8,0,7,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90076 : Forces 13 101 10 [1,0,6,0,8,0,7,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153174⟩, True.intro⟩, step153175⟩, True.intro⟩, step153176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90077 : Forces 13 101 10 [1,0,6,0,8,0,7,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43329 : Forces 13 101 9 [1,0,6,0,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90073⟩, True.intro⟩, step90074⟩, True.intro⟩, step90075⟩, True.intro⟩, step90076⟩, True.intro⟩, step90077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90078 : Forces 13 101 10 [1,0,6,0,0,8,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step90079 : Forces 13 101 10 [1,9,6,0,0,8,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90080 : Forces 13 101 10 [1,0,6,9,0,8,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step153178 : Forces 13 101 11 [1,0,6,0,9,8,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step153179 : Forces 13 101 11 [1,10,6,0,9,8,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153180 : Forces 13 101 11 [1,0,6,10,9,8,7,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153181 : Forces 13 101 11 [1,0,6,0,9,8,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153182 : Forces 13 101 11 [1,0,6,0,9,8,7,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90081 : Forces 13 101 10 [1,0,6,0,9,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153179⟩, True.intro⟩, step153180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153181⟩, True.intro⟩, step153182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153183 : Forces 13 101 11 [1,0,6,0,0,8,7,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153184 : Forces 13 101 11 [1,10,6,0,0,8,7,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step153185 : Forces 13 101 11 [1,0,6,10,0,8,7,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step153186 : Forces 13 101 11 [1,0,6,0,10,8,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step153187 : Forces 13 101 11 [1,0,6,0,0,8,7,9,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90082 : Forces 13 101 10 [1,0,6,0,0,8,7,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153184⟩, True.intro⟩, step153185⟩, step153186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90083 : Forces 13 101 10 [1,0,6,0,0,8,7,0,4,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step43330 : Forces 13 101 9 [1,0,6,0,0,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90079⟩, True.intro⟩, step90080⟩, step90081⟩, True.intro⟩, True.intro⟩, step90082⟩, True.intro⟩, step90083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90084 : Forces 13 101 10 [1,0,6,0,0,0,7,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step90085 : Forces 13 101 10 [1,9,6,0,0,0,7,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step90086 : Forces 13 101 10 [1,0,6,9,0,0,7,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step90087 : Forces 13 101 10 [1,0,6,0,9,0,7,8,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step153188 : Forces 13 101 11 [1,0,6,0,0,9,7,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153189 : Forces 13 101 11 [1,10,6,0,0,9,7,8,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153190 : Forces 13 101 11 [1,0,6,10,0,9,7,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153191 : Forces 13 101 11 [1,0,6,0,10,9,7,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step153192 : Forces 13 101 11 [1,0,6,0,0,9,7,8,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step90088 : Forces 13 101 10 [1,0,6,0,0,9,7,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153189⟩, True.intro⟩, step153190⟩, step153191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90089 : Forces 13 101 10 [1,0,6,0,0,0,7,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43331 : Forces 13 101 9 [1,0,6,0,0,0,7,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90085⟩, True.intro⟩, step90086⟩, step90087⟩, step90088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43332 : Forces 13 101 9 [1,0,6,0,0,0,7,0,4,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19364 : Forces 13 101 8 [1,0,6,0,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43327⟩, True.intro⟩, step43328⟩, step43329⟩, step43330⟩, True.intro⟩, step43331⟩, True.intro⟩, step43332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43333 : Forces 13 101 9 [1,0,6,0,0,0,0,7,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step43334 : Forces 13 101 9 [1,8,6,0,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e68a41842082102),(2,p 0x1e6962108),(1,p 0x294a)] ?_
  decide +kernel

theorem step90090 : Forces 13 101 10 [1,0,6,8,0,0,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step90091 : Forces 13 101 10 [1,9,6,8,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904d33c62902946),(2,p 0x79a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step90092 : Forces 13 101 10 [1,0,6,8,9,0,0,7,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90093 : Forces 13 101 10 [1,0,6,8,0,9,0,7,4,0,3,2] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e622394818a3162882),(357,p 0x19314918a41324e622314818a3162882),(357,p 0x19314918a41324e61e314818a3122082),(1072,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step153193 : Forces 13 101 11 [1,0,6,8,0,0,9,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step153194 : Forces 13 101 11 [1,10,6,8,0,0,9,7,4,0,3,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step153195 : Forces 13 101 11 [1,0,6,8,10,0,9,7,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step153196 : Forces 13 101 11 [1,0,6,8,0,10,9,7,4,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x326292314822394818a3162882),(869,p 0x32629229481e314814a3122082),(653,p 0xa1082)] ?_
  decide +kernel

theorem step153197 : Forces 13 101 11 [1,0,6,8,0,0,9,7,4,10,3,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step90094 : Forces 13 101 10 [1,0,6,8,0,0,9,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153194⟩, True.intro⟩, True.intro⟩, step153195⟩, step153196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90095 : Forces 13 101 10 [1,0,6,8,0,0,0,7,4,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43335 : Forces 13 101 9 [1,0,6,8,0,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90091⟩, True.intro⟩, True.intro⟩, step90092⟩, step90093⟩, step90094⟩, True.intro⟩, True.intro⟩, step90095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90096 : Forces 13 101 10 [1,0,6,0,8,0,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step329670 : Forces 13 101 13 [1,9,6,0,8,0,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step329671 : Forces 13 101 13 [1,9,6,12,8,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186)] ?_
  decide +kernel

theorem step394958 : Forces 13 101 14 [1,9,6,0,8,12,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394959 : Forces 13 101 14 [1,9,6,13,8,12,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step394960 : Forces 13 101 14 [1,9,6,0,8,12,13,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step394961 : Forces 13 101 14 [1,9,6,0,8,12,0,7,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329672 : Forces 13 101 13 [1,9,6,0,8,12,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step394958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394959⟩, True.intro⟩, True.intro⟩, step394960⟩, True.intro⟩, True.intro⟩, step394961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394962 : Forces 13 101 14 [1,9,6,0,8,0,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394963 : Forces 13 101 14 [1,9,6,13,8,0,12,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step428615 : Forces 13 101 15 [1,9,6,0,8,13,12,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450438 : Forces 13 101 18 [1,9,6,14,8,13,12,7,4,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450439 : Forces 13 101 18 [1,9,6,14,8,13,12,7,4,17,3,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step448885 : Forces 13 101 17 [1,9,6,14,8,13,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step450438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443091 : Forces 13 101 16 [1,9,6,14,8,13,12,7,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448885
  decide +kernel

theorem step428616 : Forces 13 101 15 [1,9,6,14,8,13,12,7,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step443091
  decide +kernel

theorem step428617 : Forces 13 101 15 [1,9,6,0,8,13,12,7,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394964 : Forces 13 101 14 [1,9,6,0,8,13,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394965 : Forces 13 101 14 [1,9,6,0,8,0,12,7,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329673 : Forces 13 101 13 [1,9,6,0,8,0,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step394962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394963⟩, True.intro⟩, step394964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329674 : Forces 13 101 13 [1,9,6,0,8,0,0,7,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234392 : Forces 13 101 12 [1,9,6,0,8,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329671⟩, True.intro⟩, step329672⟩, step329673⟩, True.intro⟩, True.intro⟩, step329674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153198 : Forces 13 101 11 [1,9,6,0,8,0,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234392
  decide +kernel

theorem step90097 : Forces 13 101 10 [1,9,6,0,8,0,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153198
  decide +kernel

theorem step90098 : Forces 13 101 10 [1,0,6,9,8,0,0,7,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90099 : Forces 13 101 10 [1,0,6,0,8,9,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step90100 : Forces 13 101 10 [1,0,6,0,8,0,9,7,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90101 : Forces 13 101 10 [1,0,6,0,8,0,0,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step43336 : Forces 13 101 9 [1,0,6,0,8,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90097⟩, True.intro⟩, step90098⟩, True.intro⟩, step90099⟩, step90100⟩, True.intro⟩, True.intro⟩, step90101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90102 : Forces 13 101 10 [1,0,6,0,0,8,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step329675 : Forces 13 101 13 [1,9,6,0,0,8,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394966 : Forces 13 101 14 [1,9,6,12,0,8,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428618 : Forces 13 101 15 [1,9,6,12,13,8,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428619 : Forces 13 101 15 [1,9,6,12,13,8,14,7,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428620 : Forces 13 101 15 [1,9,6,12,13,8,0,7,4,14,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step394967 : Forces 13 101 14 [1,9,6,12,13,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428619⟩, True.intro⟩, True.intro⟩, step428620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394968 : Forces 13 101 14 [1,9,6,12,0,8,13,7,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step394969 : Forces 13 101 14 [1,9,6,12,0,8,0,7,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329676 : Forces 13 101 13 [1,9,6,12,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step394966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394967⟩, True.intro⟩, step394968⟩, True.intro⟩, True.intro⟩, step394969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394970 : Forces 13 101 14 [1,9,6,0,12,8,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428621 : Forces 13 101 15 [1,9,6,13,12,8,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428622 : Forces 13 101 15 [1,9,6,13,12,8,14,7,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428623 : Forces 13 101 15 [1,9,6,13,12,8,0,7,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394971 : Forces 13 101 14 [1,9,6,13,12,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428622⟩, True.intro⟩, True.intro⟩, step428623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394972 : Forces 13 101 14 [1,9,6,0,12,8,13,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step394973 : Forces 13 101 14 [1,9,6,0,12,8,0,7,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329677 : Forces 13 101 13 [1,9,6,0,12,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step394970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394971⟩, True.intro⟩, True.intro⟩, step394972⟩, True.intro⟩, True.intro⟩, step394973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394974 : Forces 13 101 14 [1,9,6,0,0,8,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394975 : Forces 13 101 14 [1,9,6,13,0,8,12,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step428624 : Forces 13 101 15 [1,9,6,0,13,8,12,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428625 : Forces 13 101 15 [1,9,6,14,13,8,12,7,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step428626 : Forces 13 101 15 [1,9,6,0,13,8,12,7,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394976 : Forces 13 101 14 [1,9,6,0,13,8,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394977 : Forces 13 101 14 [1,9,6,0,0,8,12,7,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329678 : Forces 13 101 13 [1,9,6,0,0,8,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step394974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394975⟩, step394976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329679 : Forces 13 101 13 [1,9,6,0,0,8,0,7,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234393 : Forces 13 101 12 [1,9,6,0,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329676⟩, step329677⟩, True.intro⟩, step329678⟩, True.intro⟩, True.intro⟩, step329679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153199 : Forces 13 101 11 [1,9,6,0,0,8,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234393
  decide +kernel

theorem step90103 : Forces 13 101 10 [1,9,6,0,0,8,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153199
  decide +kernel

theorem step90104 : Forces 13 101 10 [1,0,6,9,0,8,0,7,4,0,3,2] [] Required := by
  refine priced 5000 [(53,p 0x19314918a41524e626394818a3162882),(213,p 0x19314918a41324e622314818a3162882),(319,p 0x19314916a41324e61e314818a3122082),(479,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90105 : Forces 13 101 10 [1,0,6,0,9,8,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step153200 : Forces 13 101 11 [1,0,6,0,0,8,9,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153201 : Forces 13 101 11 [1,10,6,0,0,8,9,7,4,0,3,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step153202 : Forces 13 101 11 [1,0,6,10,0,8,9,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step153203 : Forces 13 101 11 [1,0,6,0,10,8,9,7,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153204 : Forces 13 101 11 [1,0,6,0,0,8,9,7,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step90106 : Forces 13 101 10 [1,0,6,0,0,8,9,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153201⟩, True.intro⟩, step153202⟩, step153203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90107 : Forces 13 101 10 [1,0,6,0,0,8,0,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43337 : Forces 13 101 9 [1,0,6,0,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90103⟩, True.intro⟩, step90104⟩, step90105⟩, True.intro⟩, step90106⟩, True.intro⟩, True.intro⟩, step90107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90108 : Forces 13 101 10 [1,0,6,0,0,0,8,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step90109 : Forces 13 101 10 [1,9,6,0,0,0,8,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step90110 : Forces 13 101 10 [1,0,6,9,0,0,8,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step90111 : Forces 13 101 10 [1,0,6,0,9,0,8,7,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step153205 : Forces 13 101 11 [1,0,6,0,0,9,8,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step153206 : Forces 13 101 11 [1,10,6,0,0,9,8,7,4,0,3,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step153207 : Forces 13 101 11 [1,0,6,10,0,9,8,7,4,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x64c52462902d4726394818a3162882),(333,p 0x3262922d481e314814a3122082),(1333,p 0xa1082)] ?_
  decide +kernel

theorem step153208 : Forces 13 101 11 [1,0,6,0,10,9,8,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step153209 : Forces 13 101 11 [1,0,6,0,0,9,8,7,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step90112 : Forces 13 101 10 [1,0,6,0,0,9,8,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153206⟩, True.intro⟩, step153207⟩, step153208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90113 : Forces 13 101 10 [1,0,6,0,0,0,8,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step43338 : Forces 13 101 9 [1,0,6,0,0,0,8,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90109⟩, True.intro⟩, step90110⟩, step90111⟩, step90112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43339 : Forces 13 101 9 [1,0,6,0,0,0,0,7,4,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19365 : Forces 13 101 8 [1,0,6,0,0,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step43333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43334⟩, True.intro⟩, step43335⟩, step43336⟩, step43337⟩, step43338⟩, True.intro⟩, True.intro⟩, step43339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19366 : Forces 13 101 8 [1,0,6,0,0,0,0,0,4,7,3,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step19367 : Forces 13 101 8 [1,0,0,6,0,0,0,0,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
