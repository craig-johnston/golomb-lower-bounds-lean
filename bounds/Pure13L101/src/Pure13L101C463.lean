import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60948 : Forces 13 101 10 [1,5,8,0,0,0,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step60949 : Forces 13 101 10 [1,5,8,9,0,0,0,0,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262925d34cf18a40a51852882942)] ?_
  decide +kernel

theorem step113602 : Forces 13 101 11 [1,5,8,0,9,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113603 : Forces 13 101 11 [1,5,8,10,9,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step181302 : Forces 13 101 12 [1,5,8,0,9,10,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181303 : Forces 13 101 12 [1,5,8,11,9,10,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269148 : Forces 13 101 13 [1,5,8,0,9,10,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269149 : Forces 13 101 13 [1,5,8,12,9,10,11,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step269150 : Forces 13 101 13 [1,5,8,0,9,10,11,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269151 : Forces 13 101 13 [1,5,8,0,9,10,11,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181304 : Forces 13 101 12 [1,5,8,0,9,10,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269150⟩, True.intro⟩, step269151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181305 : Forces 13 101 12 [1,5,8,0,9,10,0,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181306 : Forces 13 101 12 [1,5,8,0,9,10,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113604 : Forces 13 101 11 [1,5,8,0,9,10,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181303⟩, True.intro⟩, True.intro⟩, step181304⟩, step181305⟩, True.intro⟩, step181306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181307 : Forces 13 101 12 [1,5,8,0,9,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181308 : Forces 13 101 12 [1,5,8,11,9,0,10,0,2,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step269152 : Forces 13 101 13 [1,5,8,0,9,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269153 : Forces 13 101 13 [1,5,8,12,9,11,10,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step269154 : Forces 13 101 13 [1,5,8,0,9,11,10,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269155 : Forces 13 101 13 [1,5,8,0,9,11,10,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step181309 : Forces 13 101 12 [1,5,8,0,9,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269154⟩, True.intro⟩, step269155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181310 : Forces 13 101 12 [1,5,8,0,9,0,10,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181311 : Forces 13 101 12 [1,5,8,0,9,0,10,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113605 : Forces 13 101 11 [1,5,8,0,9,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181308⟩, True.intro⟩, step181309⟩, True.intro⟩, step181310⟩, True.intro⟩, step181311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113606 : Forces 13 101 11 [1,5,8,0,9,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step113607 : Forces 13 101 11 [1,5,8,0,9,0,0,0,2,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step60950 : Forces 13 101 10 [1,5,8,0,9,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113603⟩, True.intro⟩, step113604⟩, step113605⟩, step113606⟩, True.intro⟩, step113607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113608 : Forces 13 101 11 [1,5,8,0,0,9,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step113609 : Forces 13 101 11 [1,5,8,10,0,9,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(1000,p 0x1931492e992730f18a40c51852882942),(333,p 0x3262924d31ce61a2948),(334,p 0x2639ce)] ?_
  decide +kernel

theorem step181312 : Forces 13 101 12 [1,5,8,0,10,9,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181313 : Forces 13 101 12 [1,5,8,11,10,9,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269156 : Forces 13 101 13 [1,5,8,0,10,9,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269157 : Forces 13 101 13 [1,5,8,12,10,9,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269158 : Forces 13 101 13 [1,5,8,0,10,9,11,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269159 : Forces 13 101 13 [1,5,8,0,10,9,11,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181314 : Forces 13 101 12 [1,5,8,0,10,9,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269158⟩, True.intro⟩, step269159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181315 : Forces 13 101 12 [1,5,8,0,10,9,0,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181316 : Forces 13 101 12 [1,5,8,0,10,9,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113610 : Forces 13 101 11 [1,5,8,0,10,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181313⟩, True.intro⟩, True.intro⟩, step181314⟩, step181315⟩, True.intro⟩, step181316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181317 : Forces 13 101 12 [1,5,8,0,0,9,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step181318 : Forces 13 101 12 [1,5,8,11,0,9,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269160 : Forces 13 101 13 [1,5,8,0,11,9,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269161 : Forces 13 101 13 [1,5,8,12,11,9,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step269162 : Forces 13 101 13 [1,5,8,0,11,9,10,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269163 : Forces 13 101 13 [1,5,8,0,11,9,10,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181319 : Forces 13 101 12 [1,5,8,0,11,9,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269162⟩, True.intro⟩, step269163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181320 : Forces 13 101 12 [1,5,8,0,0,9,10,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181321 : Forces 13 101 12 [1,5,8,0,0,9,10,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113611 : Forces 13 101 11 [1,5,8,0,0,9,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181318⟩, step181319⟩, True.intro⟩, True.intro⟩, step181320⟩, True.intro⟩, step181321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113612 : Forces 13 101 11 [1,5,8,0,0,9,0,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68a41842082102),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step113613 : Forces 13 101 11 [1,5,8,0,0,9,0,0,2,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step60951 : Forces 13 101 10 [1,5,8,0,0,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113609⟩, step113610⟩, True.intro⟩, step113611⟩, step113612⟩, True.intro⟩, step113613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113614 : Forces 13 101 11 [1,5,8,0,0,0,9,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step113615 : Forces 13 101 11 [1,5,8,10,0,0,9,0,2,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step181322 : Forces 13 101 12 [1,5,8,0,10,0,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181323 : Forces 13 101 12 [1,5,8,11,10,0,9,0,2,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step269164 : Forces 13 101 13 [1,5,8,0,10,11,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269165 : Forces 13 101 13 [1,5,8,12,10,11,9,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269166 : Forces 13 101 13 [1,5,8,0,10,11,9,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269167 : Forces 13 101 13 [1,5,8,0,10,11,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step181324 : Forces 13 101 12 [1,5,8,0,10,11,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269166⟩, True.intro⟩, step269167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181325 : Forces 13 101 12 [1,5,8,0,10,0,9,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181326 : Forces 13 101 12 [1,5,8,0,10,0,9,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113616 : Forces 13 101 11 [1,5,8,0,10,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181323⟩, True.intro⟩, step181324⟩, True.intro⟩, step181325⟩, True.intro⟩, step181326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181327 : Forces 13 101 12 [1,5,8,0,0,10,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step181328 : Forces 13 101 12 [1,5,8,11,0,10,9,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269168 : Forces 13 101 13 [1,5,8,0,11,10,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434118 : Forces 13 101 16 [1,5,8,12,11,10,9,0,2,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434119 : Forces 13 101 16 [1,5,8,12,11,10,9,15,2,0,3,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step434120 : Forces 13 101 16 [1,5,8,12,11,10,9,0,2,15,3,4] [] Required := by
  refine collision 2 4 8 11 20 ?_
  decide +kernel

theorem step408710 : Forces 13 101 15 [1,5,8,12,11,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step434118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434119⟩, True.intro⟩, step434120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358520 : Forces 13 101 14 [1,5,8,12,11,10,9,0,2,0,3,4] [] Required := by
  refine advance 0 3 ?_ step408710
  decide +kernel

theorem step269169 : Forces 13 101 13 [1,5,8,12,11,10,9,0,2,0,3,4] [] Required := by
  refine advance 1 3 ?_ step358520
  decide +kernel

theorem step269170 : Forces 13 101 13 [1,5,8,0,11,10,9,12,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269171 : Forces 13 101 13 [1,5,8,0,11,10,9,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181329 : Forces 13 101 12 [1,5,8,0,11,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269170⟩, True.intro⟩, step269171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181330 : Forces 13 101 12 [1,5,8,0,0,10,9,11,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181331 : Forces 13 101 12 [1,5,8,0,0,10,9,0,2,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step113617 : Forces 13 101 11 [1,5,8,0,0,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181328⟩, step181329⟩, True.intro⟩, True.intro⟩, step181330⟩, True.intro⟩, step181331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113618 : Forces 13 101 11 [1,5,8,0,0,0,9,10,2,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e6962106),(5000,p 0x6962108)] ?_
  decide +kernel

theorem step113619 : Forces 13 101 11 [1,5,8,0,0,0,9,0,2,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step60952 : Forces 13 101 10 [1,5,8,0,0,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113615⟩, step113616⟩, step113617⟩, True.intro⟩, step113618⟩, True.intro⟩, step113619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60953 : Forces 13 101 10 [1,5,8,0,0,0,0,9,2,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step60954 : Forces 13 101 10 [1,5,8,0,0,0,0,0,2,9,3,4] [] Required := by
  refine collision 0 3 8 11 14 ?_
  decide +kernel

theorem step28508 : Forces 13 101 9 [1,5,8,0,0,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60949⟩, step60950⟩, step60951⟩, step60952⟩, step60953⟩, True.intro⟩, step60954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60955 : Forces 13 101 10 [1,5,0,8,0,0,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step60956 : Forces 13 101 10 [1,5,9,8,0,0,0,0,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262925d34cf18a40a51852882942)] ?_
  decide +kernel

theorem step113620 : Forces 13 101 11 [1,5,0,8,9,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step113621 : Forces 13 101 11 [1,5,10,8,9,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step181332 : Forces 13 101 12 [1,5,0,8,9,10,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181333 : Forces 13 101 12 [1,5,11,8,9,10,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269172 : Forces 13 101 13 [1,5,0,8,9,10,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269173 : Forces 13 101 13 [1,5,12,8,9,10,11,0,2,0,3,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step269174 : Forces 13 101 13 [1,5,0,8,9,10,11,12,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269175 : Forces 13 101 13 [1,5,0,8,9,10,11,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181334 : Forces 13 101 12 [1,5,0,8,9,10,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269174⟩, True.intro⟩, step269175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181335 : Forces 13 101 12 [1,5,0,8,9,10,0,11,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step181336 : Forces 13 101 12 [1,5,0,8,9,10,0,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step113622 : Forces 13 101 11 [1,5,0,8,9,10,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181334⟩, step181335⟩, True.intro⟩, step181336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181337 : Forces 13 101 12 [1,5,0,8,9,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181338 : Forces 13 101 12 [1,5,11,8,9,0,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step269176 : Forces 13 101 13 [1,5,0,8,9,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269177 : Forces 13 101 13 [1,5,12,8,9,11,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step269178 : Forces 13 101 13 [1,5,0,8,9,11,10,12,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269179 : Forces 13 101 13 [1,5,0,8,9,11,10,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step181339 : Forces 13 101 12 [1,5,0,8,9,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269178⟩, True.intro⟩, step269179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181340 : Forces 13 101 12 [1,5,0,8,9,0,10,11,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step181341 : Forces 13 101 12 [1,5,0,8,9,0,10,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113623 : Forces 13 101 11 [1,5,0,8,9,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181338⟩, True.intro⟩, True.intro⟩, step181339⟩, True.intro⟩, step181340⟩, True.intro⟩, step181341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113624 : Forces 13 101 11 [1,5,0,8,9,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step113625 : Forces 13 101 11 [1,5,0,8,9,0,0,0,2,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step60957 : Forces 13 101 10 [1,5,0,8,9,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113621⟩, True.intro⟩, True.intro⟩, step113622⟩, step113623⟩, step113624⟩, True.intro⟩, step113625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113626 : Forces 13 101 11 [1,5,0,8,0,9,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113627 : Forces 13 101 11 [1,5,10,8,0,9,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x1931492e992730f18a40c51852882942),(417,p 0x64c524ba649cc3c62902946)] ?_
  decide +kernel

theorem step181342 : Forces 13 101 12 [1,5,0,8,10,9,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181343 : Forces 13 101 12 [1,5,11,8,10,9,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269180 : Forces 13 101 13 [1,5,0,8,10,9,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269181 : Forces 13 101 13 [1,5,12,8,10,9,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step358521 : Forces 13 101 14 [1,5,0,8,10,9,11,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358522 : Forces 13 101 14 [1,5,13,8,10,9,11,12,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358523 : Forces 13 101 14 [1,5,0,8,10,9,11,12,2,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269182 : Forces 13 101 13 [1,5,0,8,10,9,11,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269183 : Forces 13 101 13 [1,5,0,8,10,9,11,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181344 : Forces 13 101 12 [1,5,0,8,10,9,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269182⟩, True.intro⟩, step269183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181345 : Forces 13 101 12 [1,5,0,8,10,9,0,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181346 : Forces 13 101 12 [1,5,0,8,10,9,0,0,2,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113628 : Forces 13 101 11 [1,5,0,8,10,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181344⟩, step181345⟩, True.intro⟩, step181346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181347 : Forces 13 101 12 [1,5,0,8,0,9,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181348 : Forces 13 101 12 [1,5,11,8,0,9,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181349 : Forces 13 101 12 [1,5,0,8,11,9,10,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269184 : Forces 13 101 13 [1,5,0,8,0,9,10,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269185 : Forces 13 101 13 [1,5,12,8,0,9,10,11,2,0,3,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452903c62902946),(1428,p 0x294a)] ?_
  decide +kernel

theorem step269186 : Forces 13 101 13 [1,5,0,8,12,9,10,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step269187 : Forces 13 101 13 [1,5,0,8,0,9,10,11,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181350 : Forces 13 101 12 [1,5,0,8,0,9,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269185⟩, True.intro⟩, step269186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181351 : Forces 13 101 12 [1,5,0,8,0,9,10,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step113629 : Forces 13 101 11 [1,5,0,8,0,9,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181348⟩, True.intro⟩, step181349⟩, True.intro⟩, True.intro⟩, step181350⟩, True.intro⟩, step181351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113630 : Forces 13 101 11 [1,5,0,8,0,9,0,10,2,0,3,4] [] Required := by
  refine priced 9997 [(588,p 0x19314918a41324e61e31482c518828c2),(588,p 0x19314916a41324e61e31482c418820c2),(589,p 0xe738529418c6),(1176,p 0x739c294a)] ?_
  decide +kernel

theorem step113631 : Forces 13 101 11 [1,5,0,8,0,9,0,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60958 : Forces 13 101 10 [1,5,0,8,0,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113627⟩, True.intro⟩, step113628⟩, True.intro⟩, step113629⟩, step113630⟩, True.intro⟩, step113631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113632 : Forces 13 101 11 [1,5,0,8,0,0,9,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step113633 : Forces 13 101 11 [1,5,10,8,0,0,9,0,2,0,3,4] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step181352 : Forces 13 101 12 [1,5,0,8,10,0,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181353 : Forces 13 101 12 [1,5,11,8,10,0,9,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269188 : Forces 13 101 13 [1,5,0,8,10,11,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269189 : Forces 13 101 13 [1,5,12,8,10,11,9,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269190 : Forces 13 101 13 [1,5,0,8,10,11,9,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step269191 : Forces 13 101 13 [1,5,0,8,10,11,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step181354 : Forces 13 101 12 [1,5,0,8,10,11,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269190⟩, True.intro⟩, step269191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181355 : Forces 13 101 12 [1,5,0,8,10,0,9,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181356 : Forces 13 101 12 [1,5,0,8,10,0,9,0,2,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113634 : Forces 13 101 11 [1,5,0,8,10,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181353⟩, True.intro⟩, True.intro⟩, step181354⟩, True.intro⟩, step181355⟩, True.intro⟩, step181356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181357 : Forces 13 101 12 [1,5,0,8,0,10,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181358 : Forces 13 101 12 [1,5,11,8,0,10,9,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181359 : Forces 13 101 12 [1,5,0,8,11,10,9,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269192 : Forces 13 101 13 [1,5,0,8,0,10,9,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269193 : Forces 13 101 13 [1,5,12,8,0,10,9,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step269194 : Forces 13 101 13 [1,5,0,8,12,10,9,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step269195 : Forces 13 101 13 [1,5,0,8,0,10,9,11,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181360 : Forces 13 101 12 [1,5,0,8,0,10,9,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269193⟩, True.intro⟩, step269194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181361 : Forces 13 101 12 [1,5,0,8,0,10,9,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step113635 : Forces 13 101 11 [1,5,0,8,0,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181358⟩, True.intro⟩, step181359⟩, True.intro⟩, True.intro⟩, step181360⟩, True.intro⟩, step181361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113636 : Forces 13 101 11 [1,5,0,8,0,0,9,10,2,0,3,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a40a51c9a239482c518828c2),(555,p 0xc98a48b52099e31482c418820c2),(1111,p 0x34529418c6)] ?_
  decide +kernel

theorem step113637 : Forces 13 101 11 [1,5,0,8,0,0,9,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step60959 : Forces 13 101 10 [1,5,0,8,0,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113633⟩, True.intro⟩, step113634⟩, step113635⟩, True.intro⟩, step113636⟩, True.intro⟩, step113637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60960 : Forces 13 101 10 [1,5,0,8,0,0,0,9,2,0,3,4] [] Required := by
  refine priced 10001 [(556,p 0x3262923148269a239482c518828c2),(555,p 0x32629231482699e31482c418820c2),(1111,p 0xf34529418c6)] ?_
  decide +kernel

theorem step60961 : Forces 13 101 10 [1,5,0,8,0,0,0,0,2,9,3,4] [] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step28509 : Forces 13 101 9 [1,5,0,8,0,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60956⟩, True.intro⟩, step60957⟩, step60958⟩, step60959⟩, step60960⟩, True.intro⟩, step60961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
