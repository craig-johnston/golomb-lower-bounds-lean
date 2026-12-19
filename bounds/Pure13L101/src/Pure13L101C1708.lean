import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89975 : Forces 13 101 10 [1,6,0,0,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step152955 : Forces 13 101 11 [1,6,9,0,0,8,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step233991 : Forces 13 101 12 [1,6,9,10,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step233992 : Forces 13 101 12 [1,6,9,10,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step233993 : Forces 13 101 12 [1,6,9,10,0,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step233994 : Forces 13 101 12 [1,6,9,10,0,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233995 : Forces 13 101 12 [1,6,9,10,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152956 : Forces 13 101 11 [1,6,9,10,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233992⟩, True.intro⟩, step233993⟩, step233994⟩, True.intro⟩, step233995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233996 : Forces 13 101 12 [1,6,9,0,10,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step329242 : Forces 13 101 13 [1,6,9,11,10,8,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step329243 : Forces 13 101 13 [1,6,9,11,10,8,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329244 : Forces 13 101 13 [1,6,9,11,10,8,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329245 : Forces 13 101 13 [1,6,9,11,10,8,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233997 : Forces 13 101 12 [1,6,9,11,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329243⟩, step329244⟩, True.intro⟩, step329245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329246 : Forces 13 101 13 [1,6,9,0,10,8,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step394642 : Forces 13 101 14 [1,6,9,12,10,8,11,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394643 : Forces 13 101 14 [1,6,9,12,10,8,11,13,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step394644 : Forces 13 101 14 [1,6,9,12,10,8,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329247 : Forces 13 101 13 [1,6,9,12,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394643⟩, True.intro⟩, step394644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329248 : Forces 13 101 13 [1,6,9,0,10,8,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329249 : Forces 13 101 13 [1,6,9,0,10,8,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233998 : Forces 13 101 12 [1,6,9,0,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329248⟩, True.intro⟩, step329249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233999 : Forces 13 101 12 [1,6,9,0,10,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234000 : Forces 13 101 12 [1,6,9,0,10,8,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152957 : Forces 13 101 11 [1,6,9,0,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233997⟩, True.intro⟩, True.intro⟩, step233998⟩, step233999⟩, True.intro⟩, step234000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234001 : Forces 13 101 12 [1,6,9,0,0,8,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step329250 : Forces 13 101 13 [1,6,9,11,0,8,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329251 : Forces 13 101 13 [1,6,9,11,12,8,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step329252 : Forces 13 101 13 [1,6,9,11,0,8,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329253 : Forces 13 101 13 [1,6,9,11,0,8,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234002 : Forces 13 101 12 [1,6,9,11,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329251⟩, True.intro⟩, True.intro⟩, step329252⟩, True.intro⟩, step329253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329254 : Forces 13 101 13 [1,6,9,0,11,8,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step394645 : Forces 13 101 14 [1,6,9,12,11,8,10,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394646 : Forces 13 101 14 [1,6,9,12,11,8,10,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394647 : Forces 13 101 14 [1,6,9,12,11,8,10,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329255 : Forces 13 101 13 [1,6,9,12,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394646⟩, True.intro⟩, step394647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329256 : Forces 13 101 13 [1,6,9,0,11,8,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329257 : Forces 13 101 13 [1,6,9,0,11,8,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234003 : Forces 13 101 12 [1,6,9,0,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329256⟩, True.intro⟩, step329257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234004 : Forces 13 101 12 [1,6,9,0,0,8,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234005 : Forces 13 101 12 [1,6,9,0,0,8,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152958 : Forces 13 101 11 [1,6,9,0,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234002⟩, step234003⟩, True.intro⟩, True.intro⟩, step234004⟩, True.intro⟩, step234005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234006 : Forces 13 101 12 [1,6,9,0,0,8,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step329258 : Forces 13 101 13 [1,6,9,11,0,8,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329259 : Forces 13 101 13 [1,6,9,11,12,8,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step329260 : Forces 13 101 13 [1,6,9,11,0,8,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step329261 : Forces 13 101 13 [1,6,9,11,0,8,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234007 : Forces 13 101 12 [1,6,9,11,0,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329259⟩, True.intro⟩, step329260⟩, True.intro⟩, True.intro⟩, step329261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329262 : Forces 13 101 13 [1,6,9,0,11,8,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394648 : Forces 13 101 14 [1,6,9,12,11,8,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394649 : Forces 13 101 14 [1,6,9,12,11,8,13,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394650 : Forces 13 101 14 [1,6,9,12,11,8,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329263 : Forces 13 101 13 [1,6,9,12,11,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394649⟩, True.intro⟩, True.intro⟩, step394650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394651 : Forces 13 101 14 [1,6,9,0,11,8,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394652 : Forces 13 101 14 [1,6,9,13,11,8,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step394653 : Forces 13 101 14 [1,6,9,0,11,8,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329264 : Forces 13 101 13 [1,6,9,0,11,8,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329265 : Forces 13 101 13 [1,6,9,0,11,8,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234008 : Forces 13 101 12 [1,6,9,0,11,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329263⟩, True.intro⟩, True.intro⟩, step329264⟩, True.intro⟩, True.intro⟩, step329265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329266 : Forces 13 101 13 [1,6,9,0,0,8,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step329267 : Forces 13 101 13 [1,6,9,12,0,8,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394654 : Forces 13 101 14 [1,6,9,0,12,8,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394655 : Forces 13 101 14 [1,6,9,13,12,8,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step394656 : Forces 13 101 14 [1,6,9,0,12,8,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329268 : Forces 13 101 13 [1,6,9,0,12,8,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329269 : Forces 13 101 13 [1,6,9,0,0,8,11,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234009 : Forces 13 101 12 [1,6,9,0,0,8,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329267⟩, step329268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234010 : Forces 13 101 12 [1,6,9,0,0,8,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152959 : Forces 13 101 11 [1,6,9,0,0,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234007⟩, step234008⟩, True.intro⟩, step234009⟩, True.intro⟩, True.intro⟩, step234010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152960 : Forces 13 101 11 [1,6,9,0,0,8,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89976 : Forces 13 101 10 [1,6,9,0,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152956⟩, step152957⟩, True.intro⟩, step152958⟩, step152959⟩, True.intro⟩, step152960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152961 : Forces 13 101 11 [1,6,0,9,0,8,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234011 : Forces 13 101 12 [1,6,10,9,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234012 : Forces 13 101 12 [1,6,10,9,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step234013 : Forces 13 101 12 [1,6,10,9,0,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step329270 : Forces 13 101 13 [1,6,10,9,0,8,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394657 : Forces 13 101 14 [1,6,10,9,12,8,0,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394658 : Forces 13 101 14 [1,6,10,9,12,8,13,11,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394659 : Forces 13 101 14 [1,6,10,9,12,8,0,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329271 : Forces 13 101 13 [1,6,10,9,12,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394658⟩, True.intro⟩, True.intro⟩, step394659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394660 : Forces 13 101 14 [1,6,10,9,0,8,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428450 : Forces 13 101 15 [1,6,10,9,13,8,12,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step428451 : Forces 13 101 15 [1,6,10,9,13,8,12,11,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394661 : Forces 13 101 14 [1,6,10,9,13,8,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394662 : Forces 13 101 14 [1,6,10,9,0,8,12,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329272 : Forces 13 101 13 [1,6,10,9,0,8,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329273 : Forces 13 101 13 [1,6,10,9,0,8,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234014 : Forces 13 101 12 [1,6,10,9,0,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329271⟩, True.intro⟩, step329272⟩, True.intro⟩, True.intro⟩, step329273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234015 : Forces 13 101 12 [1,6,10,9,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152962 : Forces 13 101 11 [1,6,10,9,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234012⟩, True.intro⟩, step234013⟩, step234014⟩, True.intro⟩, step234015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234016 : Forces 13 101 12 [1,6,0,9,10,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234017 : Forces 13 101 12 [1,6,11,9,10,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step234018 : Forces 13 101 12 [1,6,0,9,10,8,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329274 : Forces 13 101 13 [1,6,0,9,10,8,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329275 : Forces 13 101 13 [1,6,12,9,10,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step329276 : Forces 13 101 13 [1,6,0,9,10,8,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329277 : Forces 13 101 13 [1,6,0,9,10,8,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234019 : Forces 13 101 12 [1,6,0,9,10,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329276⟩, True.intro⟩, True.intro⟩, step329277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234020 : Forces 13 101 12 [1,6,0,9,10,8,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152963 : Forces 13 101 11 [1,6,0,9,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234018⟩, step234019⟩, True.intro⟩, step234020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234021 : Forces 13 101 12 [1,6,0,9,0,8,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234022 : Forces 13 101 12 [1,6,11,9,0,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329278 : Forces 13 101 13 [1,6,0,9,11,8,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329279 : Forces 13 101 13 [1,6,12,9,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step394663 : Forces 13 101 14 [1,6,0,9,11,8,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394664 : Forces 13 101 14 [1,6,13,9,11,8,10,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step394665 : Forces 13 101 14 [1,6,0,9,11,8,10,12,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329280 : Forces 13 101 13 [1,6,0,9,11,8,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329281 : Forces 13 101 13 [1,6,0,9,11,8,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234023 : Forces 13 101 12 [1,6,0,9,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329280⟩, True.intro⟩, step329281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329282 : Forces 13 101 13 [1,6,0,9,0,8,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329283 : Forces 13 101 13 [1,6,12,9,0,8,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step329284 : Forces 13 101 13 [1,6,0,9,12,8,10,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329285 : Forces 13 101 13 [1,6,0,9,0,8,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234024 : Forces 13 101 12 [1,6,0,9,0,8,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329283⟩, True.intro⟩, step329284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234025 : Forces 13 101 12 [1,6,0,9,0,8,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step152964 : Forces 13 101 11 [1,6,0,9,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234022⟩, True.intro⟩, step234023⟩, True.intro⟩, True.intro⟩, step234024⟩, True.intro⟩, step234025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234026 : Forces 13 101 12 [1,6,0,9,0,8,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329286 : Forces 13 101 13 [1,6,11,9,0,8,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329287 : Forces 13 101 13 [1,6,11,9,12,8,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step329288 : Forces 13 101 13 [1,6,11,9,0,8,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step329289 : Forces 13 101 13 [1,6,11,9,0,8,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234027 : Forces 13 101 12 [1,6,11,9,0,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329287⟩, True.intro⟩, step329288⟩, True.intro⟩, True.intro⟩, step329289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329290 : Forces 13 101 13 [1,6,0,9,11,8,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329291 : Forces 13 101 13 [1,6,12,9,11,8,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329292 : Forces 13 101 13 [1,6,0,9,11,8,12,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329293 : Forces 13 101 13 [1,6,0,9,11,8,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234028 : Forces 13 101 12 [1,6,0,9,11,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329292⟩, True.intro⟩, True.intro⟩, step329293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329294 : Forces 13 101 13 [1,6,0,9,0,8,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329295 : Forces 13 101 13 [1,6,12,9,0,8,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step329296 : Forces 13 101 13 [1,6,0,9,12,8,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329297 : Forces 13 101 13 [1,6,0,9,0,8,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234029 : Forces 13 101 12 [1,6,0,9,0,8,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329295⟩, True.intro⟩, step329296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234030 : Forces 13 101 12 [1,6,0,9,0,8,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152965 : Forces 13 101 11 [1,6,0,9,0,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234027⟩, True.intro⟩, step234028⟩, True.intro⟩, step234029⟩, True.intro⟩, True.intro⟩, step234030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152966 : Forces 13 101 11 [1,6,0,9,0,8,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step89977 : Forces 13 101 10 [1,6,0,9,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152962⟩, True.intro⟩, step152963⟩, True.intro⟩, step152964⟩, step152965⟩, True.intro⟩, step152966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152967 : Forces 13 101 11 [1,6,0,0,9,8,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step152968 : Forces 13 101 11 [1,6,10,0,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step234031 : Forces 13 101 12 [1,6,0,10,9,8,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234032 : Forces 13 101 12 [1,6,11,10,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step234033 : Forces 13 101 12 [1,6,0,10,9,8,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329298 : Forces 13 101 13 [1,6,0,10,9,8,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329299 : Forces 13 101 13 [1,6,12,10,9,8,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step329300 : Forces 13 101 13 [1,6,0,10,9,8,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329301 : Forces 13 101 13 [1,6,0,10,9,8,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234034 : Forces 13 101 12 [1,6,0,10,9,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329300⟩, True.intro⟩, True.intro⟩, step329301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234035 : Forces 13 101 12 [1,6,0,10,9,8,0,0,4,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step152969 : Forces 13 101 11 [1,6,0,10,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234033⟩, step234034⟩, True.intro⟩, step234035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234036 : Forces 13 101 12 [1,6,0,0,9,8,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234037 : Forces 13 101 12 [1,6,11,0,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329302 : Forces 13 101 13 [1,6,0,11,9,8,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329303 : Forces 13 101 13 [1,6,12,11,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step394666 : Forces 13 101 14 [1,6,0,11,9,8,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394667 : Forces 13 101 14 [1,6,13,11,9,8,10,12,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step394668 : Forces 13 101 14 [1,6,0,11,9,8,10,12,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329304 : Forces 13 101 13 [1,6,0,11,9,8,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329305 : Forces 13 101 13 [1,6,0,11,9,8,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234038 : Forces 13 101 12 [1,6,0,11,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329304⟩, True.intro⟩, step329305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329306 : Forces 13 101 13 [1,6,0,0,9,8,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329307 : Forces 13 101 13 [1,6,12,0,9,8,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step329308 : Forces 13 101 13 [1,6,0,12,9,8,10,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329309 : Forces 13 101 13 [1,6,0,0,9,8,10,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234039 : Forces 13 101 12 [1,6,0,0,9,8,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329307⟩, step329308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234040 : Forces 13 101 12 [1,6,0,0,9,8,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step152970 : Forces 13 101 11 [1,6,0,0,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234037⟩, step234038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234039⟩, True.intro⟩, step234040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234041 : Forces 13 101 12 [1,6,0,0,9,8,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step234042 : Forces 13 101 12 [1,6,11,0,9,8,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step329310 : Forces 13 101 13 [1,6,0,11,9,8,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394669 : Forces 13 101 14 [1,6,12,11,9,8,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394670 : Forces 13 101 14 [1,6,12,11,9,8,13,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step394671 : Forces 13 101 14 [1,6,12,11,9,8,0,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329311 : Forces 13 101 13 [1,6,12,11,9,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394670⟩, True.intro⟩, True.intro⟩, step394671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329312 : Forces 13 101 13 [1,6,0,11,9,8,12,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329313 : Forces 13 101 13 [1,6,0,11,9,8,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234043 : Forces 13 101 12 [1,6,0,11,9,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329312⟩, True.intro⟩, True.intro⟩, step329313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329314 : Forces 13 101 13 [1,6,0,0,9,8,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329315 : Forces 13 101 13 [1,6,12,0,9,8,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329316 : Forces 13 101 13 [1,6,0,12,9,8,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329317 : Forces 13 101 13 [1,6,0,0,9,8,11,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234044 : Forces 13 101 12 [1,6,0,0,9,8,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329315⟩, step329316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234045 : Forces 13 101 12 [1,6,0,0,9,8,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152971 : Forces 13 101 11 [1,6,0,0,9,8,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234042⟩, step234043⟩, True.intro⟩, True.intro⟩, step234044⟩, True.intro⟩, True.intro⟩, step234045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152972 : Forces 13 101 11 [1,6,0,0,9,8,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step89978 : Forces 13 101 10 [1,6,0,0,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152968⟩, step152969⟩, True.intro⟩, True.intro⟩, step152970⟩, step152971⟩, True.intro⟩, step152972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152973 : Forces 13 101 11 [1,6,0,0,0,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step152974 : Forces 13 101 11 [1,6,10,0,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step234046 : Forces 13 101 12 [1,6,0,10,0,8,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234047 : Forces 13 101 12 [1,6,11,10,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step329318 : Forces 13 101 13 [1,6,0,10,11,8,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329319 : Forces 13 101 13 [1,6,12,10,11,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step329320 : Forces 13 101 13 [1,6,0,10,11,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329321 : Forces 13 101 13 [1,6,0,10,11,8,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234048 : Forces 13 101 12 [1,6,0,10,11,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329320⟩, True.intro⟩, step329321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329322 : Forces 13 101 13 [1,6,0,10,0,8,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329323 : Forces 13 101 13 [1,6,12,10,0,8,9,11,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step329324 : Forces 13 101 13 [1,6,0,10,12,8,9,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329325 : Forces 13 101 13 [1,6,0,10,0,8,9,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234049 : Forces 13 101 12 [1,6,0,10,0,8,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329323⟩, True.intro⟩, step329324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234050 : Forces 13 101 12 [1,6,0,10,0,8,9,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step152975 : Forces 13 101 11 [1,6,0,10,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234047⟩, True.intro⟩, step234048⟩, True.intro⟩, True.intro⟩, step234049⟩, True.intro⟩, step234050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234051 : Forces 13 101 12 [1,6,0,0,10,8,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234052 : Forces 13 101 12 [1,6,11,0,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step329326 : Forces 13 101 13 [1,6,0,11,10,8,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329327 : Forces 13 101 13 [1,6,12,11,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step329328 : Forces 13 101 13 [1,6,0,11,10,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329329 : Forces 13 101 13 [1,6,0,11,10,8,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234053 : Forces 13 101 12 [1,6,0,11,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329328⟩, True.intro⟩, step329329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329330 : Forces 13 101 13 [1,6,0,0,10,8,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329331 : Forces 13 101 13 [1,6,12,0,10,8,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step394672 : Forces 13 101 14 [1,6,0,12,10,8,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394673 : Forces 13 101 14 [1,6,13,12,10,8,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step394674 : Forces 13 101 14 [1,6,0,12,10,8,9,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329332 : Forces 13 101 13 [1,6,0,12,10,8,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329333 : Forces 13 101 13 [1,6,0,0,10,8,9,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234054 : Forces 13 101 12 [1,6,0,0,10,8,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329331⟩, step329332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234055 : Forces 13 101 12 [1,6,0,0,10,8,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152976 : Forces 13 101 11 [1,6,0,0,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234052⟩, step234053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234054⟩, True.intro⟩, step234055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234056 : Forces 13 101 12 [1,6,0,0,0,8,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234057 : Forces 13 101 12 [1,6,11,0,0,8,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step329334 : Forces 13 101 13 [1,6,0,11,0,8,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329335 : Forces 13 101 13 [1,6,12,11,0,8,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step329336 : Forces 13 101 13 [1,6,0,11,12,8,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step329337 : Forces 13 101 13 [1,6,0,11,0,8,9,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234058 : Forces 13 101 12 [1,6,0,11,0,8,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329335⟩, True.intro⟩, step329336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234059 : Forces 13 101 12 [1,6,0,0,11,8,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234060 : Forces 13 101 12 [1,6,0,0,0,8,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152977 : Forces 13 101 11 [1,6,0,0,0,8,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234057⟩, step234058⟩, step234059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152978 : Forces 13 101 11 [1,6,0,0,0,8,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step89979 : Forces 13 101 10 [1,6,0,0,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152974⟩, step152975⟩, step152976⟩, True.intro⟩, True.intro⟩, step152977⟩, True.intro⟩, step152978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152979 : Forces 13 101 11 [1,6,0,0,0,8,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step234061 : Forces 13 101 12 [1,6,10,0,0,8,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step329338 : Forces 13 101 13 [1,6,10,11,0,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428452 : Forces 13 101 15 [1,6,10,11,12,8,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428453 : Forces 13 101 15 [1,6,10,11,12,8,14,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step428454 : Forces 13 101 15 [1,6,10,11,12,8,0,9,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394675 : Forces 13 101 14 [1,6,10,11,12,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428453⟩, True.intro⟩, True.intro⟩, step428454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329339 : Forces 13 101 13 [1,6,10,11,12,8,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394675
  decide +kernel

theorem step329340 : Forces 13 101 13 [1,6,10,11,0,8,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step329341 : Forces 13 101 13 [1,6,10,11,0,8,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234062 : Forces 13 101 12 [1,6,10,11,0,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329339⟩, True.intro⟩, step329340⟩, True.intro⟩, True.intro⟩, step329341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329342 : Forces 13 101 13 [1,6,10,0,11,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428455 : Forces 13 101 15 [1,6,10,12,11,8,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428456 : Forces 13 101 15 [1,6,10,12,11,8,14,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step428457 : Forces 13 101 15 [1,6,10,12,11,8,0,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394676 : Forces 13 101 14 [1,6,10,12,11,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428456⟩, True.intro⟩, True.intro⟩, step428457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329343 : Forces 13 101 13 [1,6,10,12,11,8,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394676
  decide +kernel

theorem step428458 : Forces 13 101 15 [1,6,10,0,11,8,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428459 : Forces 13 101 15 [1,6,10,14,11,8,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428460 : Forces 13 101 15 [1,6,10,0,11,8,12,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394677 : Forces 13 101 14 [1,6,10,0,11,8,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329344 : Forces 13 101 13 [1,6,10,0,11,8,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394677
  decide +kernel

theorem step329345 : Forces 13 101 13 [1,6,10,0,11,8,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234063 : Forces 13 101 12 [1,6,10,0,11,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329343⟩, True.intro⟩, True.intro⟩, step329344⟩, True.intro⟩, True.intro⟩, step329345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329346 : Forces 13 101 13 [1,6,10,0,0,8,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step329347 : Forces 13 101 13 [1,6,10,12,0,8,11,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step329348 : Forces 13 101 13 [1,6,10,0,12,8,11,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329349 : Forces 13 101 13 [1,6,10,0,0,8,11,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234064 : Forces 13 101 12 [1,6,10,0,0,8,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329347⟩, step329348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234065 : Forces 13 101 12 [1,6,10,0,0,8,0,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152980 : Forces 13 101 11 [1,6,10,0,0,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234062⟩, step234063⟩, True.intro⟩, step234064⟩, True.intro⟩, True.intro⟩, step234065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234066 : Forces 13 101 12 [1,6,0,10,0,8,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329350 : Forces 13 101 13 [1,6,11,10,0,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428461 : Forces 13 101 15 [1,6,11,10,12,8,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428462 : Forces 13 101 15 [1,6,11,10,12,8,14,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step428463 : Forces 13 101 15 [1,6,11,10,12,8,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step394678 : Forces 13 101 14 [1,6,11,10,12,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428462⟩, True.intro⟩, True.intro⟩, step428463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329351 : Forces 13 101 13 [1,6,11,10,12,8,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394678
  decide +kernel

theorem step329352 : Forces 13 101 13 [1,6,11,10,0,8,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step329353 : Forces 13 101 13 [1,6,11,10,0,8,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234067 : Forces 13 101 12 [1,6,11,10,0,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329351⟩, True.intro⟩, step329352⟩, True.intro⟩, True.intro⟩, step329353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329354 : Forces 13 101 13 [1,6,0,10,11,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329355 : Forces 13 101 13 [1,6,12,10,11,8,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329356 : Forces 13 101 13 [1,6,0,10,11,8,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329357 : Forces 13 101 13 [1,6,0,10,11,8,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step234068 : Forces 13 101 12 [1,6,0,10,11,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329356⟩, True.intro⟩, True.intro⟩, step329357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329358 : Forces 13 101 13 [1,6,0,10,0,8,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329359 : Forces 13 101 13 [1,6,12,10,0,8,11,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step329360 : Forces 13 101 13 [1,6,0,10,12,8,11,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329361 : Forces 13 101 13 [1,6,0,10,0,8,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234069 : Forces 13 101 12 [1,6,0,10,0,8,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329359⟩, True.intro⟩, step329360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234070 : Forces 13 101 12 [1,6,0,10,0,8,0,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152981 : Forces 13 101 11 [1,6,0,10,0,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234067⟩, True.intro⟩, step234068⟩, True.intro⟩, step234069⟩, True.intro⟩, True.intro⟩, step234070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234071 : Forces 13 101 12 [1,6,0,0,10,8,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step234072 : Forces 13 101 12 [1,6,11,0,10,8,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step329362 : Forces 13 101 13 [1,6,0,11,10,8,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329363 : Forces 13 101 13 [1,6,12,11,10,8,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step329364 : Forces 13 101 13 [1,6,0,11,10,8,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step329365 : Forces 13 101 13 [1,6,0,11,10,8,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step234073 : Forces 13 101 12 [1,6,0,11,10,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329364⟩, True.intro⟩, True.intro⟩, step329365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329366 : Forces 13 101 13 [1,6,0,0,10,8,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329367 : Forces 13 101 13 [1,6,12,0,10,8,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step428464 : Forces 13 101 15 [1,6,0,12,10,8,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428465 : Forces 13 101 15 [1,6,14,12,10,8,11,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step428466 : Forces 13 101 15 [1,6,0,12,10,8,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394679 : Forces 13 101 14 [1,6,0,12,10,8,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329368 : Forces 13 101 13 [1,6,0,12,10,8,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394679
  decide +kernel

theorem step329369 : Forces 13 101 13 [1,6,0,0,10,8,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234074 : Forces 13 101 12 [1,6,0,0,10,8,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329367⟩, step329368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234075 : Forces 13 101 12 [1,6,0,0,10,8,0,9,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152982 : Forces 13 101 11 [1,6,0,0,10,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234072⟩, step234073⟩, True.intro⟩, True.intro⟩, step234074⟩, True.intro⟩, True.intro⟩, step234075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234076 : Forces 13 101 12 [1,6,0,0,0,8,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234077 : Forces 13 101 12 [1,6,11,0,0,8,10,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329370 : Forces 13 101 13 [1,6,0,11,0,8,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329371 : Forces 13 101 13 [1,6,12,11,0,8,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step329372 : Forces 13 101 13 [1,6,0,11,12,8,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step329373 : Forces 13 101 13 [1,6,0,11,0,8,10,9,4,12,3,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step234078 : Forces 13 101 12 [1,6,0,11,0,8,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329371⟩, True.intro⟩, step329372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234079 : Forces 13 101 12 [1,6,0,0,11,8,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234080 : Forces 13 101 12 [1,6,0,0,0,8,10,9,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step152983 : Forces 13 101 11 [1,6,0,0,0,8,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234077⟩, step234078⟩, step234079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152984 : Forces 13 101 11 [1,6,0,0,0,8,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89980 : Forces 13 101 10 [1,6,0,0,0,8,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step152979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152980⟩, step152981⟩, step152982⟩, True.intro⟩, step152983⟩, True.intro⟩, True.intro⟩, step152984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89981 : Forces 13 101 10 [1,6,0,0,0,8,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43300 : Forces 13 101 9 [1,6,0,0,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89976⟩, step89977⟩, step89978⟩, True.intro⟩, step89979⟩, step89980⟩, True.intro⟩, step89981⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
