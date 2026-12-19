import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62950 : Forces 13 101 10 [1,3,0,0,0,8,0,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116640 : Forces 13 101 11 [1,3,9,0,0,8,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step116641 : Forces 13 101 11 [1,3,9,10,0,8,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1053,p 0x1931492a990730f18a40a51852882942),(526,p 0x325a924d31ce61a2948),(1579,p 0x2239ce)] ?_
  decide +kernel

theorem step186179 : Forces 13 101 12 [1,3,9,0,10,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186180 : Forces 13 101 12 [1,3,9,11,10,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step409795 : Forces 13 101 15 [1,3,9,0,10,8,11,0,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434701 : Forces 13 101 16 [1,3,9,14,10,8,11,0,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434702 : Forces 13 101 16 [1,3,9,14,10,8,11,15,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step434703 : Forces 13 101 16 [1,3,9,14,10,8,11,0,6,15,2,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409796 : Forces 13 101 15 [1,3,9,14,10,8,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step434701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434702⟩, True.intro⟩, step434703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434704 : Forces 13 101 16 [1,3,9,0,10,8,11,14,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434705 : Forces 13 101 16 [1,3,9,15,10,8,11,14,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step445366 : Forces 13 101 17 [1,3,9,0,10,8,11,14,6,15,2,5] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445367 : Forces 13 101 17 [1,3,9,16,10,8,11,14,6,15,2,5] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step434706 : Forces 13 101 16 [1,3,9,0,10,8,11,14,6,15,2,5] [] Required := by
  refine splitGap ?_ step445366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409797 : Forces 13 101 15 [1,3,9,0,10,8,11,14,6,0,2,5] [] Required := by
  refine splitGap ?_ step434704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409798 : Forces 13 101 15 [1,3,9,0,10,8,11,0,6,14,2,5] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step360850 : Forces 13 101 14 [1,3,9,0,10,8,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step409795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409797⟩, True.intro⟩, step409798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274634 : Forces 13 101 13 [1,3,9,0,10,8,11,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360850
  decide +kernel

theorem step186181 : Forces 13 101 12 [1,3,9,0,10,8,11,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step274634
  decide +kernel

theorem step186182 : Forces 13 101 12 [1,3,9,0,10,8,0,11,6,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step186183 : Forces 13 101 12 [1,3,9,0,10,8,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116642 : Forces 13 101 11 [1,3,9,0,10,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186180⟩, True.intro⟩, True.intro⟩, step186181⟩, step186182⟩, True.intro⟩, step186183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186184 : Forces 13 101 12 [1,3,9,0,0,8,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step186185 : Forces 13 101 12 [1,3,9,11,0,8,10,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step409799 : Forces 13 101 15 [1,3,9,0,11,8,10,0,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434707 : Forces 13 101 16 [1,3,9,14,11,8,10,0,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434708 : Forces 13 101 16 [1,3,9,14,11,8,10,15,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step434709 : Forces 13 101 16 [1,3,9,14,11,8,10,0,6,15,2,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409800 : Forces 13 101 15 [1,3,9,14,11,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step434707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434708⟩, True.intro⟩, step434709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434710 : Forces 13 101 16 [1,3,9,0,11,8,10,14,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434711 : Forces 13 101 16 [1,3,9,15,11,8,10,14,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step445368 : Forces 13 101 17 [1,3,9,0,11,8,10,14,6,15,2,5] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445369 : Forces 13 101 17 [1,3,9,16,11,8,10,14,6,15,2,5] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step434712 : Forces 13 101 16 [1,3,9,0,11,8,10,14,6,15,2,5] [] Required := by
  refine splitGap ?_ step445368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409801 : Forces 13 101 15 [1,3,9,0,11,8,10,14,6,0,2,5] [] Required := by
  refine splitGap ?_ step434710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409802 : Forces 13 101 15 [1,3,9,0,11,8,10,0,6,14,2,5] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step360851 : Forces 13 101 14 [1,3,9,0,11,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step409799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409801⟩, True.intro⟩, step409802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274635 : Forces 13 101 13 [1,3,9,0,11,8,10,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360851
  decide +kernel

theorem step186186 : Forces 13 101 12 [1,3,9,0,11,8,10,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step274635
  decide +kernel

theorem step186187 : Forces 13 101 12 [1,3,9,0,0,8,10,11,6,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2d4a162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step186188 : Forces 13 101 12 [1,3,9,0,0,8,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116643 : Forces 13 101 11 [1,3,9,0,0,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186185⟩, step186186⟩, True.intro⟩, True.intro⟩, step186187⟩, True.intro⟩, step186188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116644 : Forces 13 101 11 [1,3,9,0,0,8,0,10,6,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step116645 : Forces 13 101 11 [1,3,9,0,0,8,0,0,6,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62951 : Forces 13 101 10 [1,3,9,0,0,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116641⟩, step116642⟩, True.intro⟩, step116643⟩, step116644⟩, True.intro⟩, step116645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116646 : Forces 13 101 11 [1,3,0,9,0,8,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116647 : Forces 13 101 11 [1,3,10,9,0,8,0,0,6,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step186189 : Forces 13 101 12 [1,3,0,9,10,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186190 : Forces 13 101 12 [1,3,11,9,10,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step186191 : Forces 13 101 12 [1,3,0,9,10,8,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274636 : Forces 13 101 13 [1,3,0,9,10,8,0,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274637 : Forces 13 101 13 [1,3,12,9,10,8,0,11,6,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step360852 : Forces 13 101 14 [1,3,0,9,10,8,12,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360853 : Forces 13 101 14 [1,3,13,9,10,8,12,11,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360854 : Forces 13 101 14 [1,3,0,9,10,8,12,11,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274638 : Forces 13 101 13 [1,3,0,9,10,8,12,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274639 : Forces 13 101 13 [1,3,0,9,10,8,0,11,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186192 : Forces 13 101 12 [1,3,0,9,10,8,0,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274638⟩, True.intro⟩, True.intro⟩, step274639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186193 : Forces 13 101 12 [1,3,0,9,10,8,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116648 : Forces 13 101 11 [1,3,0,9,10,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186191⟩, step186192⟩, True.intro⟩, step186193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186194 : Forces 13 101 12 [1,3,0,9,0,8,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step274640 : Forces 13 101 13 [1,3,11,9,0,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step274641 : Forces 13 101 13 [1,3,11,9,12,8,10,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step274642 : Forces 13 101 13 [1,3,11,9,0,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274643 : Forces 13 101 13 [1,3,11,9,0,8,10,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186195 : Forces 13 101 12 [1,3,11,9,0,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274641⟩, True.intro⟩, True.intro⟩, step274642⟩, True.intro⟩, step274643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274644 : Forces 13 101 13 [1,3,0,9,11,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step360855 : Forces 13 101 14 [1,3,12,9,11,8,10,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360856 : Forces 13 101 14 [1,3,12,9,11,8,10,13,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step360857 : Forces 13 101 14 [1,3,12,9,11,8,10,0,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274645 : Forces 13 101 13 [1,3,12,9,11,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step360855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360856⟩, True.intro⟩, step360857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274646 : Forces 13 101 13 [1,3,0,9,11,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274647 : Forces 13 101 13 [1,3,0,9,11,8,10,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186196 : Forces 13 101 12 [1,3,0,9,11,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274646⟩, True.intro⟩, step274647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274648 : Forces 13 101 13 [1,3,0,9,0,8,10,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274649 : Forces 13 101 13 [1,3,12,9,0,8,10,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step274650 : Forces 13 101 13 [1,3,0,9,12,8,10,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274651 : Forces 13 101 13 [1,3,0,9,0,8,10,11,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step186197 : Forces 13 101 12 [1,3,0,9,0,8,10,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274649⟩, True.intro⟩, step274650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186198 : Forces 13 101 12 [1,3,0,9,0,8,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116649 : Forces 13 101 11 [1,3,0,9,0,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186195⟩, True.intro⟩, step186196⟩, True.intro⟩, True.intro⟩, step186197⟩, True.intro⟩, step186198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186199 : Forces 13 101 12 [1,3,0,9,0,8,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274652 : Forces 13 101 13 [1,3,11,9,0,8,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step274653 : Forces 13 101 13 [1,3,11,9,12,8,0,10,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step274654 : Forces 13 101 13 [1,3,11,9,0,8,12,10,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step274655 : Forces 13 101 13 [1,3,11,9,0,8,0,10,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186200 : Forces 13 101 12 [1,3,11,9,0,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274653⟩, True.intro⟩, step274654⟩, True.intro⟩, True.intro⟩, step274655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274656 : Forces 13 101 13 [1,3,0,9,11,8,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274657 : Forces 13 101 13 [1,3,12,9,11,8,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274658 : Forces 13 101 13 [1,3,0,9,11,8,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274659 : Forces 13 101 13 [1,3,0,9,11,8,0,10,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186201 : Forces 13 101 12 [1,3,0,9,11,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274658⟩, True.intro⟩, True.intro⟩, step274659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274660 : Forces 13 101 13 [1,3,0,9,0,8,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274661 : Forces 13 101 13 [1,3,12,9,0,8,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274662 : Forces 13 101 13 [1,3,0,9,12,8,11,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274663 : Forces 13 101 13 [1,3,0,9,0,8,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186202 : Forces 13 101 12 [1,3,0,9,0,8,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274661⟩, True.intro⟩, step274662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186203 : Forces 13 101 12 [1,3,0,9,0,8,0,10,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116650 : Forces 13 101 11 [1,3,0,9,0,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186200⟩, True.intro⟩, step186201⟩, True.intro⟩, step186202⟩, True.intro⟩, True.intro⟩, step186203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116651 : Forces 13 101 11 [1,3,0,9,0,8,0,0,6,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62952 : Forces 13 101 10 [1,3,0,9,0,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116647⟩, True.intro⟩, step116648⟩, True.intro⟩, step116649⟩, step116650⟩, True.intro⟩, step116651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116652 : Forces 13 101 11 [1,3,0,0,9,8,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step186204 : Forces 13 101 12 [1,3,10,0,9,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186205 : Forces 13 101 12 [1,3,10,11,9,8,0,0,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931492e992730739439c8)] ?_
  decide +kernel

theorem step274664 : Forces 13 101 13 [1,3,10,0,9,8,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274665 : Forces 13 101 13 [1,3,10,12,9,8,11,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step434713 : Forces 13 101 16 [1,3,10,0,9,8,11,12,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434714 : Forces 13 101 16 [1,3,10,15,9,8,11,12,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step434715 : Forces 13 101 16 [1,3,10,0,9,8,11,12,6,15,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409803 : Forces 13 101 15 [1,3,10,0,9,8,11,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step434713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360858 : Forces 13 101 14 [1,3,10,0,9,8,11,12,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409803
  decide +kernel

theorem step274666 : Forces 13 101 13 [1,3,10,0,9,8,11,12,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360858
  decide +kernel

theorem step274667 : Forces 13 101 13 [1,3,10,0,9,8,11,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186206 : Forces 13 101 12 [1,3,10,0,9,8,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274666⟩, True.intro⟩, step274667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186207 : Forces 13 101 12 [1,3,10,0,9,8,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186208 : Forces 13 101 12 [1,3,10,0,9,8,0,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116653 : Forces 13 101 11 [1,3,10,0,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186205⟩, True.intro⟩, True.intro⟩, step186206⟩, step186207⟩, True.intro⟩, step186208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186209 : Forces 13 101 12 [1,3,0,10,9,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186210 : Forces 13 101 12 [1,3,11,10,9,8,0,0,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931492e992730739439c8)] ?_
  decide +kernel

theorem step186211 : Forces 13 101 12 [1,3,0,10,9,8,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step186212 : Forces 13 101 12 [1,3,0,10,9,8,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186213 : Forces 13 101 12 [1,3,0,10,9,8,0,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step116654 : Forces 13 101 11 [1,3,0,10,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186211⟩, step186212⟩, True.intro⟩, step186213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186214 : Forces 13 101 12 [1,3,0,0,9,8,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274668 : Forces 13 101 13 [1,3,11,0,9,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274669 : Forces 13 101 13 [1,3,11,12,9,8,10,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274670 : Forces 13 101 13 [1,3,11,0,9,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274671 : Forces 13 101 13 [1,3,11,0,9,8,10,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186215 : Forces 13 101 12 [1,3,11,0,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274670⟩, True.intro⟩, step274671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274672 : Forces 13 101 13 [1,3,0,11,9,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274673 : Forces 13 101 13 [1,3,12,11,9,8,10,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274674 : Forces 13 101 13 [1,3,0,11,9,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274675 : Forces 13 101 13 [1,3,0,11,9,8,10,0,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step186216 : Forces 13 101 12 [1,3,0,11,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274674⟩, True.intro⟩, step274675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186217 : Forces 13 101 12 [1,3,0,0,9,8,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186218 : Forces 13 101 12 [1,3,0,0,9,8,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116655 : Forces 13 101 11 [1,3,0,0,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186215⟩, step186216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186217⟩, True.intro⟩, step186218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186219 : Forces 13 101 12 [1,3,0,0,9,8,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step274676 : Forces 13 101 13 [1,3,11,0,9,8,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step360859 : Forces 13 101 14 [1,3,11,12,9,8,0,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360860 : Forces 13 101 14 [1,3,11,12,9,8,13,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360861 : Forces 13 101 14 [1,3,11,12,9,8,0,10,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274677 : Forces 13 101 13 [1,3,11,12,9,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360860⟩, True.intro⟩, True.intro⟩, step360861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360862 : Forces 13 101 14 [1,3,11,0,9,8,12,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360863 : Forces 13 101 14 [1,3,11,13,9,8,12,10,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360864 : Forces 13 101 14 [1,3,11,0,9,8,12,10,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274678 : Forces 13 101 13 [1,3,11,0,9,8,12,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274679 : Forces 13 101 13 [1,3,11,0,9,8,0,10,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186220 : Forces 13 101 12 [1,3,11,0,9,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274677⟩, True.intro⟩, True.intro⟩, step274678⟩, True.intro⟩, True.intro⟩, step274679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274680 : Forces 13 101 13 [1,3,0,11,9,8,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274681 : Forces 13 101 13 [1,3,12,11,9,8,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274682 : Forces 13 101 13 [1,3,0,11,9,8,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274683 : Forces 13 101 13 [1,3,0,11,9,8,0,10,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step186221 : Forces 13 101 12 [1,3,0,11,9,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274682⟩, True.intro⟩, True.intro⟩, step274683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274684 : Forces 13 101 13 [1,3,0,0,9,8,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274685 : Forces 13 101 13 [1,3,12,0,9,8,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274686 : Forces 13 101 13 [1,3,0,12,9,8,11,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274687 : Forces 13 101 13 [1,3,0,0,9,8,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186222 : Forces 13 101 12 [1,3,0,0,9,8,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274685⟩, step274686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186223 : Forces 13 101 12 [1,3,0,0,9,8,0,10,6,11,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step116656 : Forces 13 101 11 [1,3,0,0,9,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186220⟩, step186221⟩, True.intro⟩, True.intro⟩, step186222⟩, True.intro⟩, True.intro⟩, step186223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116657 : Forces 13 101 11 [1,3,0,0,9,8,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62953 : Forces 13 101 10 [1,3,0,0,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116653⟩, step116654⟩, True.intro⟩, True.intro⟩, step116655⟩, step116656⟩, True.intro⟩, step116657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116658 : Forces 13 101 11 [1,3,0,0,0,8,9,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step186224 : Forces 13 101 12 [1,3,10,0,0,8,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step274688 : Forces 13 101 13 [1,3,10,11,0,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step274689 : Forces 13 101 13 [1,3,10,11,12,8,9,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step274690 : Forces 13 101 13 [1,3,10,11,0,8,9,12,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step274691 : Forces 13 101 13 [1,3,10,11,0,8,9,0,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186225 : Forces 13 101 12 [1,3,10,11,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274689⟩, True.intro⟩, True.intro⟩, step274690⟩, True.intro⟩, step274691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274692 : Forces 13 101 13 [1,3,10,0,11,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434716 : Forces 13 101 16 [1,3,10,12,11,8,9,0,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445370 : Forces 13 101 17 [1,3,10,12,11,8,9,15,6,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step445371 : Forces 13 101 17 [1,3,10,12,11,8,9,15,6,16,2,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step434717 : Forces 13 101 16 [1,3,10,12,11,8,9,15,6,0,2,5] [] Required := by
  refine splitGap ?_ step445370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434718 : Forces 13 101 16 [1,3,10,12,11,8,9,0,6,15,2,5] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step409804 : Forces 13 101 15 [1,3,10,12,11,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step434716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434717⟩, True.intro⟩, step434718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360865 : Forces 13 101 14 [1,3,10,12,11,8,9,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409804
  decide +kernel

theorem step274693 : Forces 13 101 13 [1,3,10,12,11,8,9,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360865
  decide +kernel

theorem step434719 : Forces 13 101 16 [1,3,10,0,11,8,9,12,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434720 : Forces 13 101 16 [1,3,10,15,11,8,9,12,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step434721 : Forces 13 101 16 [1,3,10,0,11,8,9,12,6,15,2,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step409805 : Forces 13 101 15 [1,3,10,0,11,8,9,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step434719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360866 : Forces 13 101 14 [1,3,10,0,11,8,9,12,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409805
  decide +kernel

theorem step274694 : Forces 13 101 13 [1,3,10,0,11,8,9,12,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360866
  decide +kernel

theorem step274695 : Forces 13 101 13 [1,3,10,0,11,8,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186226 : Forces 13 101 12 [1,3,10,0,11,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274694⟩, True.intro⟩, step274695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186227 : Forces 13 101 12 [1,3,10,0,0,8,9,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186228 : Forces 13 101 12 [1,3,10,0,0,8,9,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116659 : Forces 13 101 11 [1,3,10,0,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186225⟩, step186226⟩, True.intro⟩, True.intro⟩, step186227⟩, True.intro⟩, step186228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186229 : Forces 13 101 12 [1,3,0,10,0,8,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step274696 : Forces 13 101 13 [1,3,11,10,0,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step360867 : Forces 13 101 14 [1,3,11,10,12,8,9,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360868 : Forces 13 101 14 [1,3,11,10,12,8,9,13,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step360869 : Forces 13 101 14 [1,3,11,10,12,8,9,0,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274697 : Forces 13 101 13 [1,3,11,10,12,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step360867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360868⟩, True.intro⟩, step360869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274698 : Forces 13 101 13 [1,3,11,10,0,8,9,12,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step274699 : Forces 13 101 13 [1,3,11,10,0,8,9,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186230 : Forces 13 101 12 [1,3,11,10,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274697⟩, True.intro⟩, True.intro⟩, step274698⟩, True.intro⟩, step274699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274700 : Forces 13 101 13 [1,3,0,10,11,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step360870 : Forces 13 101 14 [1,3,12,10,11,8,9,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360871 : Forces 13 101 14 [1,3,12,10,11,8,9,13,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step360872 : Forces 13 101 14 [1,3,12,10,11,8,9,0,6,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274701 : Forces 13 101 13 [1,3,12,10,11,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step360870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360871⟩, True.intro⟩, step360872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274702 : Forces 13 101 13 [1,3,0,10,11,8,9,12,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274703 : Forces 13 101 13 [1,3,0,10,11,8,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186231 : Forces 13 101 12 [1,3,0,10,11,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274702⟩, True.intro⟩, step274703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186232 : Forces 13 101 12 [1,3,0,10,0,8,9,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186233 : Forces 13 101 12 [1,3,0,10,0,8,9,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step116660 : Forces 13 101 11 [1,3,0,10,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186230⟩, True.intro⟩, step186231⟩, True.intro⟩, True.intro⟩, step186232⟩, True.intro⟩, step186233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186234 : Forces 13 101 12 [1,3,0,0,10,8,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274704 : Forces 13 101 13 [1,3,11,0,10,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274705 : Forces 13 101 13 [1,3,11,12,10,8,9,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274706 : Forces 13 101 13 [1,3,11,0,10,8,9,12,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step274707 : Forces 13 101 13 [1,3,11,0,10,8,9,0,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186235 : Forces 13 101 12 [1,3,11,0,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274706⟩, True.intro⟩, step274707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274708 : Forces 13 101 13 [1,3,0,11,10,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274709 : Forces 13 101 13 [1,3,12,11,10,8,9,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274710 : Forces 13 101 13 [1,3,0,11,10,8,9,12,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step274711 : Forces 13 101 13 [1,3,0,11,10,8,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step186236 : Forces 13 101 12 [1,3,0,11,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274710⟩, True.intro⟩, step274711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186237 : Forces 13 101 12 [1,3,0,0,10,8,9,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step186238 : Forces 13 101 12 [1,3,0,0,10,8,9,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116661 : Forces 13 101 11 [1,3,0,0,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186235⟩, step186236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186237⟩, True.intro⟩, step186238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186239 : Forces 13 101 12 [1,3,0,0,0,8,9,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step274712 : Forces 13 101 13 [1,3,11,0,0,8,9,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step274713 : Forces 13 101 13 [1,3,11,12,0,8,9,10,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step360873 : Forces 13 101 14 [1,3,11,0,12,8,9,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360874 : Forces 13 101 14 [1,3,11,13,12,8,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step360875 : Forces 13 101 14 [1,3,11,0,12,8,9,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274714 : Forces 13 101 13 [1,3,11,0,12,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274715 : Forces 13 101 13 [1,3,11,0,0,8,9,10,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186240 : Forces 13 101 12 [1,3,11,0,0,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274713⟩, step274714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274716 : Forces 13 101 13 [1,3,0,11,0,8,9,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274717 : Forces 13 101 13 [1,3,12,11,0,8,9,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360876 : Forces 13 101 14 [1,3,0,11,12,8,9,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360877 : Forces 13 101 14 [1,3,13,11,12,8,9,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360878 : Forces 13 101 14 [1,3,0,11,12,8,9,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274718 : Forces 13 101 13 [1,3,0,11,12,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274719 : Forces 13 101 13 [1,3,0,11,0,8,9,10,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186241 : Forces 13 101 12 [1,3,0,11,0,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274717⟩, True.intro⟩, step274718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186242 : Forces 13 101 12 [1,3,0,0,11,8,9,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186243 : Forces 13 101 12 [1,3,0,0,0,8,9,10,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step116662 : Forces 13 101 11 [1,3,0,0,0,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186240⟩, step186241⟩, step186242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116663 : Forces 13 101 11 [1,3,0,0,0,8,9,0,6,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62954 : Forces 13 101 10 [1,3,0,0,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116659⟩, step116660⟩, step116661⟩, True.intro⟩, True.intro⟩, step116662⟩, True.intro⟩, step116663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116664 : Forces 13 101 11 [1,3,0,0,0,8,0,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step186244 : Forces 13 101 12 [1,3,10,0,0,8,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step186245 : Forces 13 101 12 [1,3,10,11,0,8,0,9,6,0,2,5] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step274720 : Forces 13 101 13 [1,3,10,0,11,8,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step274721 : Forces 13 101 13 [1,3,10,12,11,8,0,9,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step445372 : Forces 13 101 17 [1,3,10,0,11,8,12,9,6,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445373 : Forces 13 101 17 [1,3,10,16,11,8,12,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step445374 : Forces 13 101 17 [1,3,10,0,11,8,12,9,6,16,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434722 : Forces 13 101 16 [1,3,10,0,11,8,12,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step445372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409806 : Forces 13 101 15 [1,3,10,0,11,8,12,9,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step434722
  decide +kernel

theorem step360879 : Forces 13 101 14 [1,3,10,0,11,8,12,9,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409806
  decide +kernel

theorem step274722 : Forces 13 101 13 [1,3,10,0,11,8,12,9,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360879
  decide +kernel

theorem step274723 : Forces 13 101 13 [1,3,10,0,11,8,0,9,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186246 : Forces 13 101 12 [1,3,10,0,11,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274721⟩, True.intro⟩, True.intro⟩, step274722⟩, True.intro⟩, True.intro⟩, step274723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274724 : Forces 13 101 13 [1,3,10,0,0,8,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step274725 : Forces 13 101 13 [1,3,10,12,0,8,11,9,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step274726 : Forces 13 101 13 [1,3,10,0,12,8,11,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274727 : Forces 13 101 13 [1,3,10,0,0,8,11,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186247 : Forces 13 101 12 [1,3,10,0,0,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274725⟩, step274726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186248 : Forces 13 101 12 [1,3,10,0,0,8,0,9,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116665 : Forces 13 101 11 [1,3,10,0,0,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186245⟩, step186246⟩, True.intro⟩, step186247⟩, True.intro⟩, True.intro⟩, step186248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186249 : Forces 13 101 12 [1,3,0,10,0,8,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186250 : Forces 13 101 12 [1,3,11,10,0,8,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274728 : Forces 13 101 13 [1,3,0,10,11,8,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274729 : Forces 13 101 13 [1,3,12,10,11,8,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274730 : Forces 13 101 13 [1,3,0,10,11,8,12,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274731 : Forces 13 101 13 [1,3,0,10,11,8,0,9,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186251 : Forces 13 101 12 [1,3,0,10,11,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274730⟩, True.intro⟩, True.intro⟩, step274731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274732 : Forces 13 101 13 [1,3,0,10,0,8,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274733 : Forces 13 101 13 [1,3,12,10,0,8,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274734 : Forces 13 101 13 [1,3,0,10,12,8,11,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274735 : Forces 13 101 13 [1,3,0,10,0,8,11,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186252 : Forces 13 101 12 [1,3,0,10,0,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274733⟩, True.intro⟩, step274734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186253 : Forces 13 101 12 [1,3,0,10,0,8,0,9,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116666 : Forces 13 101 11 [1,3,0,10,0,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186250⟩, True.intro⟩, step186251⟩, True.intro⟩, step186252⟩, True.intro⟩, True.intro⟩, step186253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186254 : Forces 13 101 12 [1,3,0,0,10,8,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step186255 : Forces 13 101 12 [1,3,11,0,10,8,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274736 : Forces 13 101 13 [1,3,0,11,10,8,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274737 : Forces 13 101 13 [1,3,12,11,10,8,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274738 : Forces 13 101 13 [1,3,0,11,10,8,12,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step274739 : Forces 13 101 13 [1,3,0,11,10,8,0,9,6,12,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step186256 : Forces 13 101 12 [1,3,0,11,10,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274738⟩, True.intro⟩, True.intro⟩, step274739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274740 : Forces 13 101 13 [1,3,0,0,10,8,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274741 : Forces 13 101 13 [1,3,12,0,10,8,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360880 : Forces 13 101 14 [1,3,0,12,10,8,11,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360881 : Forces 13 101 14 [1,3,13,12,10,8,11,9,6,0,2,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step360882 : Forces 13 101 14 [1,3,0,12,10,8,11,9,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274742 : Forces 13 101 13 [1,3,0,12,10,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274743 : Forces 13 101 13 [1,3,0,0,10,8,11,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186257 : Forces 13 101 12 [1,3,0,0,10,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274741⟩, step274742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186258 : Forces 13 101 12 [1,3,0,0,10,8,0,9,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116667 : Forces 13 101 11 [1,3,0,0,10,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186255⟩, step186256⟩, True.intro⟩, True.intro⟩, step186257⟩, True.intro⟩, True.intro⟩, step186258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186259 : Forces 13 101 12 [1,3,0,0,0,8,10,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step186260 : Forces 13 101 12 [1,3,11,0,0,8,10,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274744 : Forces 13 101 13 [1,3,0,11,0,8,10,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274745 : Forces 13 101 13 [1,3,12,11,0,8,10,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360883 : Forces 13 101 14 [1,3,0,11,12,8,10,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360884 : Forces 13 101 14 [1,3,13,11,12,8,10,9,6,0,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step360885 : Forces 13 101 14 [1,3,0,11,12,8,10,9,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274746 : Forces 13 101 13 [1,3,0,11,12,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274747 : Forces 13 101 13 [1,3,0,11,0,8,10,9,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186261 : Forces 13 101 12 [1,3,0,11,0,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274745⟩, True.intro⟩, step274746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186262 : Forces 13 101 12 [1,3,0,0,11,8,10,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186263 : Forces 13 101 12 [1,3,0,0,0,8,10,9,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116668 : Forces 13 101 11 [1,3,0,0,0,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186260⟩, step186261⟩, step186262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116669 : Forces 13 101 11 [1,3,0,0,0,8,0,9,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62955 : Forces 13 101 10 [1,3,0,0,0,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step116664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116665⟩, step116666⟩, step116667⟩, True.intro⟩, step116668⟩, True.intro⟩, True.intro⟩, step116669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62956 : Forces 13 101 10 [1,3,0,0,0,8,0,0,6,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29536 : Forces 13 101 9 [1,3,0,0,0,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step62950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62951⟩, step62952⟩, step62953⟩, True.intro⟩, step62954⟩, step62955⟩, True.intro⟩, step62956⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
