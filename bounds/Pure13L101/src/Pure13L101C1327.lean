import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80743 : Forces 13 101 10 [1,7,5,0,0,0,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step80744 : Forces 13 101 10 [1,7,5,9,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step141373 : Forces 13 101 11 [1,7,5,0,9,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step141374 : Forces 13 101 11 [1,7,5,10,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step141375 : Forces 13 101 11 [1,7,5,0,9,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step141376 : Forces 13 101 11 [1,7,5,0,9,0,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step219000 : Forces 13 101 12 [1,7,5,0,9,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219001 : Forces 13 101 12 [1,7,5,11,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step439958 : Forces 13 101 16 [1,7,5,0,9,11,3,0,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439959 : Forces 13 101 16 [1,7,5,15,9,11,3,0,10,0,4,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step447493 : Forces 13 101 17 [1,7,5,0,9,11,3,15,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447494 : Forces 13 101 17 [1,7,5,16,9,11,3,15,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step447495 : Forces 13 101 17 [1,7,5,0,9,11,3,15,10,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step439960 : Forces 13 101 16 [1,7,5,0,9,11,3,15,10,0,4,2] [] Required := by
  refine splitGap ?_ step447493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447496 : Forces 13 101 17 [1,7,5,0,9,11,3,0,10,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step447497 : Forces 13 101 17 [1,7,5,16,9,11,3,0,10,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step447498 : Forces 13 101 17 [1,7,5,0,9,11,3,16,10,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step439961 : Forces 13 101 16 [1,7,5,0,9,11,3,0,10,15,4,2] [] Required := by
  refine splitGap ?_ step447496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421585 : Forces 13 101 15 [1,7,5,0,9,11,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step439958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439960⟩, True.intro⟩, step439961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383096 : Forces 13 101 14 [1,7,5,0,9,11,3,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421585
  decide +kernel

theorem step312061 : Forces 13 101 13 [1,7,5,0,9,11,3,0,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step383096
  decide +kernel

theorem step219002 : Forces 13 101 12 [1,7,5,0,9,11,3,0,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step312061
  decide +kernel

theorem step439962 : Forces 13 101 16 [1,7,5,0,9,0,3,11,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439963 : Forces 13 101 16 [1,7,5,15,9,0,3,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step439964 : Forces 13 101 16 [1,7,5,0,9,15,3,11,10,0,4,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step439965 : Forces 13 101 16 [1,7,5,0,9,0,3,11,10,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step421586 : Forces 13 101 15 [1,7,5,0,9,0,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step439962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439963⟩, True.intro⟩, step439964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383097 : Forces 13 101 14 [1,7,5,0,9,0,3,11,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step421586
  decide +kernel

theorem step312062 : Forces 13 101 13 [1,7,5,0,9,0,3,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step383097
  decide +kernel

theorem step219003 : Forces 13 101 12 [1,7,5,0,9,0,3,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step312062
  decide +kernel

theorem step219004 : Forces 13 101 12 [1,7,5,0,9,0,3,0,10,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x22420e1cc6122106)] ?_
  decide +kernel

theorem step141377 : Forces 13 101 11 [1,7,5,0,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219001⟩, True.intro⟩, step219002⟩, True.intro⟩, step219003⟩, True.intro⟩, step219004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141378 : Forces 13 101 11 [1,7,5,0,9,0,3,0,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x2689083863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step80745 : Forces 13 101 10 [1,7,5,0,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141374⟩, True.intro⟩, step141375⟩, True.intro⟩, step141376⟩, step141377⟩, step141378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80746 : Forces 13 101 10 [1,7,5,0,0,9,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80747 : Forces 13 101 10 [1,7,5,0,0,0,3,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step141379 : Forces 13 101 11 [1,7,5,0,0,0,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step141380 : Forces 13 101 11 [1,7,5,10,0,0,3,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step219005 : Forces 13 101 12 [1,7,5,0,10,0,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219006 : Forces 13 101 12 [1,7,5,11,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step439966 : Forces 13 101 16 [1,7,5,0,10,11,3,0,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447499 : Forces 13 101 17 [1,7,5,15,10,11,3,0,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447500 : Forces 13 101 17 [1,7,5,15,10,11,3,16,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step447501 : Forces 13 101 17 [1,7,5,15,10,11,3,0,9,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step439967 : Forces 13 101 16 [1,7,5,15,10,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step447499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447500⟩, True.intro⟩, step447501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439968 : Forces 13 101 16 [1,7,5,0,10,11,3,15,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step439969 : Forces 13 101 16 [1,7,5,0,10,11,3,0,9,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step421587 : Forces 13 101 15 [1,7,5,0,10,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step439966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439968⟩, True.intro⟩, step439969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383098 : Forces 13 101 14 [1,7,5,0,10,11,3,0,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421587
  decide +kernel

theorem step312063 : Forces 13 101 13 [1,7,5,0,10,11,3,0,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step383098
  decide +kernel

theorem step219007 : Forces 13 101 12 [1,7,5,0,10,11,3,0,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step312063
  decide +kernel

theorem step439970 : Forces 13 101 16 [1,7,5,0,10,0,3,11,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439971 : Forces 13 101 16 [1,7,5,15,10,0,3,11,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step447502 : Forces 13 101 17 [1,7,5,0,10,15,3,11,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447503 : Forces 13 101 17 [1,7,5,16,10,15,3,11,9,0,4,2] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step447504 : Forces 13 101 17 [1,7,5,0,10,15,3,11,9,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step439972 : Forces 13 101 16 [1,7,5,0,10,15,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step447502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447505 : Forces 13 101 17 [1,7,5,0,10,0,3,11,9,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447506 : Forces 13 101 17 [1,7,5,16,10,0,3,11,9,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step447507 : Forces 13 101 17 [1,7,5,0,10,16,3,11,9,15,4,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step439973 : Forces 13 101 16 [1,7,5,0,10,0,3,11,9,15,4,2] [] Required := by
  refine splitGap ?_ step447505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447506⟩, True.intro⟩, step447507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421588 : Forces 13 101 15 [1,7,5,0,10,0,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step439970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439971⟩, True.intro⟩, step439972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383099 : Forces 13 101 14 [1,7,5,0,10,0,3,11,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step421588
  decide +kernel

theorem step312064 : Forces 13 101 13 [1,7,5,0,10,0,3,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step383099
  decide +kernel

theorem step219008 : Forces 13 101 12 [1,7,5,0,10,0,3,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step312064
  decide +kernel

theorem step219009 : Forces 13 101 12 [1,7,5,0,10,0,3,0,9,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x22420e1cc6122106)] ?_
  decide +kernel

theorem step141381 : Forces 13 101 11 [1,7,5,0,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219006⟩, True.intro⟩, step219007⟩, True.intro⟩, step219008⟩, True.intro⟩, step219009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141382 : Forces 13 101 11 [1,7,5,0,0,10,3,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step141383 : Forces 13 101 11 [1,7,5,0,0,0,3,10,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141384 : Forces 13 101 11 [1,7,5,0,0,0,3,0,9,10,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79658841842082102),(1666,p 0x44841c7962108),(3334,p 0x1a294a)] ?_
  decide +kernel

theorem step80748 : Forces 13 101 10 [1,7,5,0,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141380⟩, step141381⟩, step141382⟩, True.intro⟩, step141383⟩, True.intro⟩, step141384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80749 : Forces 13 101 10 [1,7,5,0,0,0,3,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step38537 : Forces 13 101 9 [1,7,5,0,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80744⟩, step80745⟩, step80746⟩, True.intro⟩, step80747⟩, step80748⟩, step80749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17347 : Forces 13 101 8 [1,7,5,0,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step38537
  decide +kernel

theorem step38538 : Forces 13 101 9 [1,0,5,7,0,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step38539 : Forces 13 101 9 [1,8,5,7,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step38540 : Forces 13 101 9 [1,0,5,7,8,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step80750 : Forces 13 101 10 [1,0,5,7,0,8,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step80751 : Forces 13 101 10 [1,9,5,7,0,8,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step80752 : Forces 13 101 10 [1,0,5,7,9,8,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80753 : Forces 13 101 10 [1,0,5,7,0,8,3,9,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step80754 : Forces 13 101 10 [1,0,5,7,0,8,3,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80755 : Forces 13 101 10 [1,0,5,7,0,8,3,0,0,9,4,2] [] Required := by
  refine priced 10001 [(326,p 0xcb2620e25062241481ca3162882),(870,p 0xca64a0e21061e314814a3122082),(543,p 0x9a2420e14a50e1882)] ?_
  decide +kernel

theorem step38541 : Forces 13 101 9 [1,0,5,7,0,8,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80751⟩, True.intro⟩, True.intro⟩, step80752⟩, True.intro⟩, True.intro⟩, step80753⟩, step80754⟩, step80755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38542 : Forces 13 101 9 [1,0,5,7,0,0,3,8,0,0,4,2] [] Required := by
  refine priced 10000 [(488,p 0x32c98940c49c9a241481ca3162882),(853,p 0x32a92940949c89a294814a3122082),(244,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step38543 : Forces 13 101 9 [1,0,5,7,0,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(658,p 0x3262924c941c89e294814a3122082),(395,p 0x3252924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step38544 : Forces 13 101 9 [1,0,5,7,0,0,3,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step17348 : Forces 13 101 8 [1,0,5,7,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38539⟩, True.intro⟩, True.intro⟩, step38540⟩, step38541⟩, True.intro⟩, step38542⟩, step38543⟩, step38544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38545 : Forces 13 101 9 [1,0,5,0,7,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141385 : Forces 13 101 11 [1,8,5,0,7,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step141386 : Forces 13 101 11 [1,8,5,10,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step141387 : Forces 13 101 11 [1,8,5,0,7,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141388 : Forces 13 101 11 [1,8,5,0,7,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step219010 : Forces 13 101 12 [1,8,5,0,7,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219011 : Forces 13 101 12 [1,8,5,11,7,0,3,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step219012 : Forces 13 101 12 [1,8,5,0,7,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step219013 : Forces 13 101 12 [1,8,5,0,7,0,3,11,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step219014 : Forces 13 101 12 [1,8,5,0,7,0,3,0,10,11,4,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step141389 : Forces 13 101 11 [1,8,5,0,7,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219011⟩, True.intro⟩, step219012⟩, True.intro⟩, step219013⟩, True.intro⟩, step219014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141390 : Forces 13 101 11 [1,8,5,0,7,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step80756 : Forces 13 101 10 [1,8,5,0,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141386⟩, True.intro⟩, step141387⟩, True.intro⟩, step141388⟩, step141389⟩, step141390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38546 : Forces 13 101 9 [1,8,5,0,7,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80756
  decide +kernel

theorem step38547 : Forces 13 101 9 [1,0,5,8,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step80757 : Forces 13 101 10 [1,0,5,0,7,8,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step80758 : Forces 13 101 10 [1,9,5,0,7,8,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80759 : Forces 13 101 10 [1,0,5,9,7,8,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80760 : Forces 13 101 10 [1,0,5,0,7,8,3,9,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step141391 : Forces 13 101 11 [1,0,5,0,7,8,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141392 : Forces 13 101 11 [1,10,5,0,7,8,3,0,9,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141393 : Forces 13 101 11 [1,0,5,10,7,8,3,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step141394 : Forces 13 101 11 [1,0,5,0,7,8,3,10,9,0,4,2] [] Required := by
  refine priced 80 [(2,p 0xc98a48c520628e314614a2911c831e3882),(4,p 0x19314914a40f1883122082),(5,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step141395 : Forces 13 101 11 [1,0,5,0,7,8,3,0,9,10,4,2] [] Required := by
  refine priced 10000 [(357,p 0x32620e29061082911c83162882),(1072,p 0x11210710830b10830e1882),(714,p 0x890838b10830e1882)] ?_
  decide +kernel

theorem step80761 : Forces 13 101 10 [1,0,5,0,7,8,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141392⟩, True.intro⟩, step141393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141394⟩, True.intro⟩, step141395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80762 : Forces 13 101 10 [1,0,5,0,7,8,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step38548 : Forces 13 101 9 [1,0,5,0,7,8,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80758⟩, True.intro⟩, step80759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80760⟩, step80761⟩, step80762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80763 : Forces 13 101 10 [1,0,5,0,7,0,3,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step312065 : Forces 13 101 13 [1,9,5,0,7,0,3,8,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383100 : Forces 13 101 14 [1,9,5,12,7,0,3,8,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383101 : Forces 13 101 14 [1,9,5,12,7,13,3,8,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step383102 : Forces 13 101 14 [1,9,5,12,7,0,3,8,13,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step383103 : Forces 13 101 14 [1,9,5,12,7,0,3,8,0,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step312066 : Forces 13 101 13 [1,9,5,12,7,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step383100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383101⟩, True.intro⟩, True.intro⟩, step383102⟩, step383103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312067 : Forces 13 101 13 [1,9,5,0,7,12,3,8,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step383104 : Forces 13 101 14 [1,9,5,0,7,0,3,8,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step383105 : Forces 13 101 14 [1,9,5,13,7,0,3,8,12,0,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step383106 : Forces 13 101 14 [1,9,5,0,7,13,3,8,12,0,4,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step447508 : Forces 13 101 17 [1,9,5,0,7,0,3,8,12,13,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447509 : Forces 13 101 17 [1,9,5,16,7,0,3,8,12,13,4,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step447510 : Forces 13 101 17 [1,9,5,0,7,16,3,8,12,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439974 : Forces 13 101 16 [1,9,5,0,7,0,3,8,12,13,4,2] [] Required := by
  refine splitGap ?_ step447508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447509⟩, True.intro⟩, step447510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421589 : Forces 13 101 15 [1,9,5,0,7,0,3,8,12,13,4,2] [] Required := by
  refine advance 0 3 ?_ step439974
  decide +kernel

theorem step383107 : Forces 13 101 14 [1,9,5,0,7,0,3,8,12,13,4,2] [] Required := by
  refine advance 1 3 ?_ step421589
  decide +kernel

theorem step312068 : Forces 13 101 13 [1,9,5,0,7,0,3,8,12,0,4,2] [] Required := by
  refine splitGap ?_ step383104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383105⟩, True.intro⟩, step383106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383108 : Forces 13 101 14 [1,9,5,0,7,0,3,8,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383109 : Forces 13 101 14 [1,9,5,13,7,0,3,8,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step383110 : Forces 13 101 14 [1,9,5,0,7,13,3,8,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step450056 : Forces 13 101 18 [1,9,5,0,7,0,3,8,13,12,4,2] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step450057 : Forces 13 101 18 [1,9,5,17,7,0,3,8,13,12,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450058 : Forces 13 101 18 [1,9,5,0,7,17,3,8,13,12,4,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step447511 : Forces 13 101 17 [1,9,5,0,7,0,3,8,13,12,4,2] [] Required := by
  refine splitGap ?_ step450056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450057⟩, True.intro⟩, step450058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439975 : Forces 13 101 16 [1,9,5,0,7,0,3,8,13,12,4,2] [] Required := by
  refine advance 9 11 ?_ step447511
  decide +kernel

theorem step421590 : Forces 13 101 15 [1,9,5,0,7,0,3,8,13,12,4,2] [] Required := by
  refine advance 0 3 ?_ step439975
  decide +kernel

theorem step383111 : Forces 13 101 14 [1,9,5,0,7,0,3,8,13,12,4,2] [] Required := by
  refine advance 1 3 ?_ step421590
  decide +kernel

theorem step312069 : Forces 13 101 13 [1,9,5,0,7,0,3,8,0,12,4,2] [] Required := by
  refine splitGap ?_ step383108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383109⟩, True.intro⟩, step383110⟩, True.intro⟩, True.intro⟩, step383111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219015 : Forces 13 101 12 [1,9,5,0,7,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step312065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312066⟩, True.intro⟩, step312067⟩, True.intro⟩, True.intro⟩, step312068⟩, step312069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141396 : Forces 13 101 11 [1,9,5,0,7,0,3,8,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step219015
  decide +kernel

theorem step80764 : Forces 13 101 10 [1,9,5,0,7,0,3,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141396
  decide +kernel

theorem step80765 : Forces 13 101 10 [1,0,5,9,7,0,3,8,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step80766 : Forces 13 101 10 [1,0,5,0,7,9,3,8,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80767 : Forces 13 101 10 [1,0,5,0,7,0,3,8,9,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step141397 : Forces 13 101 11 [1,0,5,0,7,0,3,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step141398 : Forces 13 101 11 [1,10,5,0,7,0,3,8,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step141399 : Forces 13 101 11 [1,0,5,10,7,0,3,8,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step141400 : Forces 13 101 11 [1,0,5,0,7,10,3,8,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step141401 : Forces 13 101 11 [1,0,5,0,7,0,3,8,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80768 : Forces 13 101 10 [1,0,5,0,7,0,3,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step141397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141398⟩, True.intro⟩, step141399⟩, True.intro⟩, step141400⟩, True.intro⟩, True.intro⟩, step141401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38549 : Forces 13 101 9 [1,0,5,0,7,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step80763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80764⟩, True.intro⟩, step80765⟩, True.intro⟩, step80766⟩, True.intro⟩, True.intro⟩, step80767⟩, step80768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80769 : Forces 13 101 10 [1,0,5,0,7,0,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219016 : Forces 13 101 12 [1,9,5,0,7,0,3,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219017 : Forces 13 101 12 [1,9,5,11,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step219018 : Forces 13 101 12 [1,9,5,0,7,11,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step219019 : Forces 13 101 12 [1,9,5,0,7,0,3,11,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step219020 : Forces 13 101 12 [1,9,5,0,7,0,3,0,8,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step141402 : Forces 13 101 11 [1,9,5,0,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step219016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219017⟩, True.intro⟩, step219018⟩, True.intro⟩, step219019⟩, True.intro⟩, step219020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80770 : Forces 13 101 10 [1,9,5,0,7,0,3,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141402
  decide +kernel

theorem step80771 : Forces 13 101 10 [1,0,5,9,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step141403 : Forces 13 101 11 [1,0,5,0,7,9,3,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141404 : Forces 13 101 11 [1,10,5,0,7,9,3,0,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141405 : Forces 13 101 11 [1,0,5,10,7,9,3,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141406 : Forces 13 101 11 [1,0,5,0,7,9,3,10,8,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520628e314618a29320831e3882),(371,p 0x19314918a40d1883122082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step141407 : Forces 13 101 11 [1,0,5,0,7,9,3,0,8,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step80772 : Forces 13 101 10 [1,0,5,0,7,9,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step141403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141404⟩, True.intro⟩, step141405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141406⟩, True.intro⟩, step141407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80773 : Forces 13 101 10 [1,0,5,0,7,0,3,9,8,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step80774 : Forces 13 101 10 [1,0,5,0,7,0,3,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38550 : Forces 13 101 9 [1,0,5,0,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80770⟩, True.intro⟩, step80771⟩, True.intro⟩, step80772⟩, True.intro⟩, step80773⟩, True.intro⟩, step80774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80775 : Forces 13 101 10 [1,0,5,0,7,0,3,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80776 : Forces 13 101 10 [1,9,5,0,7,0,3,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step80777 : Forces 13 101 10 [1,0,5,9,7,0,3,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step80778 : Forces 13 101 10 [1,0,5,0,7,9,3,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step80779 : Forces 13 101 10 [1,0,5,0,7,0,3,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80780 : Forces 13 101 10 [1,0,5,0,7,0,3,0,9,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38551 : Forces 13 101 9 [1,0,5,0,7,0,3,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step80775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80776⟩, True.intro⟩, step80777⟩, True.intro⟩, step80778⟩, True.intro⟩, step80779⟩, step80780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17349 : Forces 13 101 8 [1,0,5,0,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38546⟩, True.intro⟩, step38547⟩, True.intro⟩, step38548⟩, True.intro⟩, step38549⟩, step38550⟩, step38551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38552 : Forces 13 101 9 [1,0,5,0,0,7,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step38553 : Forces 13 101 9 [1,8,5,0,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x5d344841c6922106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step80781 : Forces 13 101 10 [1,0,5,8,0,7,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step80782 : Forces 13 101 10 [1,9,5,8,0,7,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80783 : Forces 13 101 10 [1,0,5,8,9,7,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80784 : Forces 13 101 10 [1,0,5,8,0,7,3,9,0,0,4,2] [] Required := by
  refine priced 10007 [(426,p 0x1964c4a0624e312626494820a31e3882),(35,p 0x653252812938d14a4122082),(106,p 0x32992940d14a40e1882),(958,p 0xca64a5014a50e1882),(106,p 0x324a5214a50e1882)] ?_
  decide +kernel

theorem step80785 : Forces 13 101 10 [1,0,5,8,0,7,3,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80786 : Forces 13 101 10 [1,0,5,8,0,7,3,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38554 : Forces 13 101 9 [1,0,5,8,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80782⟩, True.intro⟩, True.intro⟩, step80783⟩, True.intro⟩, True.intro⟩, step80784⟩, step80785⟩, step80786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80787 : Forces 13 101 10 [1,0,5,0,8,7,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step80788 : Forces 13 101 10 [1,9,5,0,8,7,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80789 : Forces 13 101 10 [1,0,5,9,8,7,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80790 : Forces 13 101 10 [1,0,5,0,8,7,3,9,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step219021 : Forces 13 101 12 [1,0,5,0,8,7,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step383112 : Forces 13 101 14 [1,11,5,0,8,7,3,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383113 : Forces 13 101 14 [1,11,5,13,8,7,3,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step383114 : Forces 13 101 14 [1,11,5,0,8,7,3,13,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383115 : Forces 13 101 14 [1,11,5,0,8,7,3,0,9,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312070 : Forces 13 101 13 [1,11,5,0,8,7,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step383112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383114⟩, True.intro⟩, step383115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219022 : Forces 13 101 12 [1,11,5,0,8,7,3,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step312070
  decide +kernel

theorem step219023 : Forces 13 101 12 [1,0,5,11,8,7,3,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step219024 : Forces 13 101 12 [1,0,5,0,8,7,3,11,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48b1483122082),(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step219025 : Forces 13 101 12 [1,0,5,0,8,7,3,0,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141408 : Forces 13 101 11 [1,0,5,0,8,7,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219022⟩, True.intro⟩, step219023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219024⟩, True.intro⟩, step219025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80791 : Forces 13 101 10 [1,0,5,0,8,7,3,0,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141408
  decide +kernel

theorem step80792 : Forces 13 101 10 [1,0,5,0,8,7,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step38555 : Forces 13 101 9 [1,0,5,0,8,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80788⟩, True.intro⟩, step80789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80790⟩, step80791⟩, step80792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38556 : Forces 13 101 9 [1,0,5,0,0,7,3,8,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step80793 : Forces 13 101 10 [1,0,5,0,0,7,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step80794 : Forces 13 101 10 [1,9,5,0,0,7,3,0,8,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80795 : Forces 13 101 10 [1,0,5,9,0,7,3,0,8,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step219026 : Forces 13 101 12 [1,0,5,0,9,7,3,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step219027 : Forces 13 101 12 [1,11,5,0,9,7,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step219028 : Forces 13 101 12 [1,0,5,11,9,7,3,0,8,0,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step219029 : Forces 13 101 12 [1,0,5,0,9,7,3,11,8,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step219030 : Forces 13 101 12 [1,0,5,0,9,7,3,0,8,11,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step141409 : Forces 13 101 11 [1,0,5,0,9,7,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step219026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219027⟩, True.intro⟩, step219028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219029⟩, True.intro⟩, step219030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80796 : Forces 13 101 10 [1,0,5,0,9,7,3,0,8,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141409
  decide +kernel

theorem step80797 : Forces 13 101 10 [1,0,5,0,0,7,3,9,8,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x19314918a40c51c628c55320831e3882),(252,p 0x19314918a40c51c628c4d120831a3082),(1263,p 0x629434910830e1882),(303,p 0x10840a1082)] ?_
  decide +kernel

theorem step80798 : Forces 13 101 10 [1,0,5,0,0,7,3,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38557 : Forces 13 101 9 [1,0,5,0,0,7,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80794⟩, True.intro⟩, step80795⟩, step80796⟩, True.intro⟩, True.intro⟩, step80797⟩, True.intro⟩, step80798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80799 : Forces 13 101 10 [1,0,5,0,0,7,3,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step80800 : Forces 13 101 10 [1,9,5,0,0,7,3,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step80801 : Forces 13 101 10 [1,0,5,9,0,7,3,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step80802 : Forces 13 101 10 [1,0,5,0,9,7,3,0,0,8,4,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step80803 : Forces 13 101 10 [1,0,5,0,0,7,3,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80804 : Forces 13 101 10 [1,0,5,0,0,7,3,0,9,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38558 : Forces 13 101 9 [1,0,5,0,0,7,3,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step80799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80800⟩, True.intro⟩, step80801⟩, step80802⟩, True.intro⟩, True.intro⟩, step80803⟩, step80804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17350 : Forces 13 101 8 [1,0,5,0,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38553⟩, True.intro⟩, step38554⟩, step38555⟩, True.intro⟩, True.intro⟩, step38556⟩, step38557⟩, step38558⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
