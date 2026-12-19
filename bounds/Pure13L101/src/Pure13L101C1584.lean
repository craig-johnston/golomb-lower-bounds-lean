import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42311 : Forces 13 101 9 [1,0,6,0,4,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step149608 : Forces 13 101 11 [1,8,6,0,4,0,7,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149609 : Forces 13 101 11 [1,8,6,10,4,0,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149610 : Forces 13 101 11 [1,8,6,0,4,10,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step228244 : Forces 13 101 12 [1,8,6,0,4,0,7,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228245 : Forces 13 101 12 [1,8,6,11,4,0,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step228246 : Forces 13 101 12 [1,8,6,0,4,11,7,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321751 : Forces 13 101 13 [1,8,6,0,4,0,7,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321752 : Forces 13 101 13 [1,8,6,12,4,0,7,10,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step389342 : Forces 13 101 14 [1,8,6,0,4,12,7,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389343 : Forces 13 101 14 [1,8,6,13,4,12,7,10,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step389344 : Forces 13 101 14 [1,8,6,0,4,12,7,10,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321753 : Forces 13 101 13 [1,8,6,0,4,12,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step389342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321754 : Forces 13 101 13 [1,8,6,0,4,0,7,10,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228247 : Forces 13 101 12 [1,8,6,0,4,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321752⟩, True.intro⟩, step321753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228248 : Forces 13 101 12 [1,8,6,0,4,0,7,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149611 : Forces 13 101 11 [1,8,6,0,4,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step228244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228245⟩, True.intro⟩, step228246⟩, True.intro⟩, True.intro⟩, step228247⟩, step228248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228249 : Forces 13 101 12 [1,8,6,0,4,0,7,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228250 : Forces 13 101 12 [1,8,6,11,4,0,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step228251 : Forces 13 101 12 [1,8,6,0,4,11,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321755 : Forces 13 101 13 [1,8,6,0,4,0,7,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321756 : Forces 13 101 13 [1,8,6,12,4,0,7,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step389345 : Forces 13 101 14 [1,8,6,0,4,12,7,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389346 : Forces 13 101 14 [1,8,6,13,4,12,7,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step389347 : Forces 13 101 14 [1,8,6,0,4,12,7,11,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321757 : Forces 13 101 13 [1,8,6,0,4,12,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step389345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321758 : Forces 13 101 13 [1,8,6,0,4,0,7,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step228252 : Forces 13 101 12 [1,8,6,0,4,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321756⟩, True.intro⟩, step321757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228253 : Forces 13 101 12 [1,8,6,0,4,0,7,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149612 : Forces 13 101 11 [1,8,6,0,4,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228250⟩, True.intro⟩, step228251⟩, True.intro⟩, step228252⟩, True.intro⟩, step228253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149613 : Forces 13 101 11 [1,8,6,0,4,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87555 : Forces 13 101 10 [1,8,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149609⟩, True.intro⟩, step149610⟩, True.intro⟩, step149611⟩, step149612⟩, step149613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42312 : Forces 13 101 9 [1,8,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87555
  decide +kernel

theorem step42313 : Forces 13 101 9 [1,0,6,8,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step87556 : Forces 13 101 10 [1,0,6,0,4,8,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step87557 : Forces 13 101 10 [1,9,6,0,4,8,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step87558 : Forces 13 101 10 [1,0,6,9,4,8,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step149614 : Forces 13 101 11 [1,0,6,0,4,8,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149615 : Forces 13 101 11 [1,10,6,0,4,8,7,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step149616 : Forces 13 101 11 [1,0,6,10,4,8,7,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step149617 : Forces 13 101 11 [1,0,6,0,4,8,7,9,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step149618 : Forces 13 101 11 [1,0,6,0,4,8,7,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87559 : Forces 13 101 10 [1,0,6,0,4,8,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149615⟩, True.intro⟩, step149616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149617⟩, step149618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149619 : Forces 13 101 11 [1,0,6,0,4,8,7,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step389348 : Forces 13 101 14 [1,10,6,0,4,8,7,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389349 : Forces 13 101 14 [1,10,6,13,4,8,7,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step425577 : Forces 13 101 15 [1,10,6,0,4,8,7,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425578 : Forces 13 101 15 [1,10,6,14,4,8,7,13,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step425579 : Forces 13 101 15 [1,10,6,0,4,8,7,13,9,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step389350 : Forces 13 101 14 [1,10,6,0,4,8,7,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step425577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389351 : Forces 13 101 14 [1,10,6,0,4,8,7,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321759 : Forces 13 101 13 [1,10,6,0,4,8,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389350⟩, True.intro⟩, step389351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228254 : Forces 13 101 12 [1,10,6,0,4,8,7,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321759
  decide +kernel

theorem step149620 : Forces 13 101 11 [1,10,6,0,4,8,7,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228254
  decide +kernel

theorem step149621 : Forces 13 101 11 [1,0,6,10,4,8,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149622 : Forces 13 101 11 [1,0,6,0,4,8,7,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step149623 : Forces 13 101 11 [1,0,6,0,4,8,7,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87560 : Forces 13 101 10 [1,0,6,0,4,8,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149620⟩, True.intro⟩, step149621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149622⟩, True.intro⟩, step149623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87561 : Forces 13 101 10 [1,0,6,0,4,8,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42314 : Forces 13 101 9 [1,0,6,0,4,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87557⟩, True.intro⟩, step87558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87559⟩, step87560⟩, step87561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87562 : Forces 13 101 10 [1,0,6,0,4,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step87563 : Forces 13 101 10 [1,9,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step87564 : Forces 13 101 10 [1,0,6,9,4,0,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step149624 : Forces 13 101 11 [1,0,6,0,4,9,7,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149625 : Forces 13 101 11 [1,10,6,0,4,9,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step149626 : Forces 13 101 11 [1,0,6,10,4,9,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step228255 : Forces 13 101 12 [1,0,6,0,4,9,7,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228256 : Forces 13 101 12 [1,11,6,0,4,9,7,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228257 : Forces 13 101 12 [1,0,6,11,4,9,7,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228258 : Forces 13 101 12 [1,0,6,0,4,9,7,8,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149627 : Forces 13 101 11 [1,0,6,0,4,9,7,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step228255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228256⟩, True.intro⟩, step228257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149628 : Forces 13 101 11 [1,0,6,0,4,9,7,8,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87565 : Forces 13 101 10 [1,0,6,0,4,9,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149625⟩, True.intro⟩, step149626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149627⟩, step149628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149629 : Forces 13 101 11 [1,0,6,0,4,0,7,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149630 : Forces 13 101 11 [1,10,6,0,4,0,7,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step149631 : Forces 13 101 11 [1,0,6,10,4,0,7,8,9,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xc98a48c520528e4c8314398818c3162882),(312,p 0x64c5245a904c8314398818c3162882),(625,p 0x326292294822398a18c4162882)] ?_
  decide +kernel

theorem step149632 : Forces 13 101 11 [1,0,6,0,4,10,7,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149633 : Forces 13 101 11 [1,0,6,0,4,0,7,8,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87566 : Forces 13 101 10 [1,0,6,0,4,0,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step149629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149630⟩, True.intro⟩, step149631⟩, True.intro⟩, step149632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149634 : Forces 13 101 11 [1,0,6,0,4,0,7,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step389352 : Forces 13 101 14 [1,10,6,0,4,0,7,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step389353 : Forces 13 101 14 [1,10,6,13,4,0,7,8,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step389354 : Forces 13 101 14 [1,10,6,0,4,13,7,8,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step389355 : Forces 13 101 14 [1,10,6,0,4,0,7,8,13,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step321760 : Forces 13 101 13 [1,10,6,0,4,0,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step389352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389353⟩, True.intro⟩, step389354⟩, True.intro⟩, True.intro⟩, step389355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228259 : Forces 13 101 12 [1,10,6,0,4,0,7,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321760
  decide +kernel

theorem step149635 : Forces 13 101 11 [1,10,6,0,4,0,7,8,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step228259
  decide +kernel

theorem step149636 : Forces 13 101 11 [1,0,6,10,4,0,7,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149637 : Forces 13 101 11 [1,0,6,0,4,10,7,8,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step149638 : Forces 13 101 11 [1,0,6,0,4,0,7,8,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87567 : Forces 13 101 10 [1,0,6,0,4,0,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step149634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149635⟩, True.intro⟩, step149636⟩, True.intro⟩, step149637⟩, True.intro⟩, True.intro⟩, step149638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42315 : Forces 13 101 9 [1,0,6,0,4,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87563⟩, True.intro⟩, step87564⟩, True.intro⟩, step87565⟩, True.intro⟩, True.intro⟩, step87566⟩, step87567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87568 : Forces 13 101 10 [1,0,6,0,4,0,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step228260 : Forces 13 101 12 [1,9,6,0,4,0,7,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228261 : Forces 13 101 12 [1,9,6,11,4,0,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228262 : Forces 13 101 12 [1,9,6,0,4,11,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321761 : Forces 13 101 13 [1,9,6,0,4,0,7,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321762 : Forces 13 101 13 [1,9,6,12,4,0,7,11,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step321763 : Forces 13 101 13 [1,9,6,0,4,12,7,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step321764 : Forces 13 101 13 [1,9,6,0,4,0,7,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228263 : Forces 13 101 12 [1,9,6,0,4,0,7,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321762⟩, True.intro⟩, step321763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228264 : Forces 13 101 12 [1,9,6,0,4,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149639 : Forces 13 101 11 [1,9,6,0,4,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228261⟩, True.intro⟩, step228262⟩, True.intro⟩, step228263⟩, True.intro⟩, step228264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87569 : Forces 13 101 10 [1,9,6,0,4,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149639
  decide +kernel

theorem step87570 : Forces 13 101 10 [1,0,6,9,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step149640 : Forces 13 101 11 [1,0,6,0,4,9,7,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149641 : Forces 13 101 11 [1,10,6,0,4,9,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step149642 : Forces 13 101 11 [1,0,6,10,4,9,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step228265 : Forces 13 101 12 [1,0,6,0,4,9,7,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228266 : Forces 13 101 12 [1,11,6,0,4,9,7,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228267 : Forces 13 101 12 [1,0,6,11,4,9,7,10,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step228268 : Forces 13 101 12 [1,0,6,0,4,9,7,10,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149643 : Forces 13 101 11 [1,0,6,0,4,9,7,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228266⟩, True.intro⟩, step228267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149644 : Forces 13 101 11 [1,0,6,0,4,9,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87571 : Forces 13 101 10 [1,0,6,0,4,9,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149641⟩, True.intro⟩, step149642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149643⟩, True.intro⟩, step149644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149645 : Forces 13 101 11 [1,0,6,0,4,0,7,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149646 : Forces 13 101 11 [1,10,6,0,4,0,7,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step149647 : Forces 13 101 11 [1,0,6,10,4,0,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step149648 : Forces 13 101 11 [1,0,6,0,4,10,7,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149649 : Forces 13 101 11 [1,0,6,0,4,0,7,9,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87572 : Forces 13 101 10 [1,0,6,0,4,0,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step149645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149646⟩, True.intro⟩, step149647⟩, True.intro⟩, step149648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87573 : Forces 13 101 10 [1,0,6,0,4,0,7,0,8,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42316 : Forces 13 101 9 [1,0,6,0,4,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87569⟩, True.intro⟩, step87570⟩, True.intro⟩, step87571⟩, True.intro⟩, step87572⟩, True.intro⟩, step87573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87574 : Forces 13 101 10 [1,0,6,0,4,0,7,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step87575 : Forces 13 101 10 [1,9,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1765,p 0x32990838f1cc5162906),(588,p 0x26890838f18c5162906),(588,p 0x9a2420e3463142108),(2353,p 0x4210)] ?_
  decide +kernel

theorem step87576 : Forces 13 101 10 [1,0,6,9,4,0,7,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87577 : Forces 13 101 10 [1,0,6,0,4,9,7,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step149650 : Forces 13 101 11 [1,0,6,0,4,0,7,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step149651 : Forces 13 101 11 [1,10,6,0,4,0,7,9,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step149652 : Forces 13 101 11 [1,0,6,10,4,0,7,9,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step149653 : Forces 13 101 11 [1,0,6,0,4,10,7,9,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0xc92940d14830e1882),(2,p 0xc92940b14830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step149654 : Forces 13 101 11 [1,0,6,0,4,0,7,9,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87578 : Forces 13 101 10 [1,0,6,0,4,0,7,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step149650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149651⟩, True.intro⟩, step149652⟩, True.intro⟩, step149653⟩, True.intro⟩, True.intro⟩, step149654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87579 : Forces 13 101 10 [1,0,6,0,4,0,7,0,9,8,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42317 : Forces 13 101 9 [1,0,6,0,4,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step87574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87575⟩, True.intro⟩, step87576⟩, True.intro⟩, step87577⟩, True.intro⟩, step87578⟩, step87579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19135 : Forces 13 101 8 [1,0,6,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42312⟩, True.intro⟩, step42313⟩, True.intro⟩, step42314⟩, True.intro⟩, step42315⟩, step42316⟩, step42317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42318 : Forces 13 101 9 [1,0,6,0,4,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step149655 : Forces 13 101 11 [1,8,6,0,4,0,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step149656 : Forces 13 101 11 [1,8,6,10,4,0,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149657 : Forces 13 101 11 [1,8,6,0,4,10,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step228269 : Forces 13 101 12 [1,8,6,0,4,0,10,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228270 : Forces 13 101 12 [1,8,6,11,4,0,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step228271 : Forces 13 101 12 [1,8,6,0,4,11,10,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321765 : Forces 13 101 13 [1,8,6,0,4,0,10,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321766 : Forces 13 101 13 [1,8,6,12,4,0,10,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step389356 : Forces 13 101 14 [1,8,6,0,4,12,10,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389357 : Forces 13 101 14 [1,8,6,13,4,12,10,7,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step389358 : Forces 13 101 14 [1,8,6,0,4,12,10,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321767 : Forces 13 101 13 [1,8,6,0,4,12,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step389356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321768 : Forces 13 101 13 [1,8,6,0,4,0,10,7,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228272 : Forces 13 101 12 [1,8,6,0,4,0,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step321765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321766⟩, True.intro⟩, step321767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228273 : Forces 13 101 12 [1,8,6,0,4,0,10,7,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149658 : Forces 13 101 11 [1,8,6,0,4,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228270⟩, True.intro⟩, step228271⟩, True.intro⟩, True.intro⟩, step228272⟩, step228273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228274 : Forces 13 101 12 [1,8,6,0,4,0,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228275 : Forces 13 101 12 [1,8,6,11,4,0,0,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step228276 : Forces 13 101 12 [1,8,6,0,4,11,0,7,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321769 : Forces 13 101 13 [1,8,6,0,4,0,11,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321770 : Forces 13 101 13 [1,8,6,12,4,0,11,7,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step389359 : Forces 13 101 14 [1,8,6,0,4,12,11,7,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389360 : Forces 13 101 14 [1,8,6,13,4,12,11,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389361 : Forces 13 101 14 [1,8,6,0,4,12,11,7,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321771 : Forces 13 101 13 [1,8,6,0,4,12,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step389359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321772 : Forces 13 101 13 [1,8,6,0,4,0,11,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228277 : Forces 13 101 12 [1,8,6,0,4,0,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step321769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321770⟩, True.intro⟩, step321771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228278 : Forces 13 101 12 [1,8,6,0,4,0,0,7,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149659 : Forces 13 101 11 [1,8,6,0,4,0,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step228274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228275⟩, True.intro⟩, step228276⟩, step228277⟩, True.intro⟩, True.intro⟩, step228278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149660 : Forces 13 101 11 [1,8,6,0,4,0,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87580 : Forces 13 101 10 [1,8,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149656⟩, True.intro⟩, step149657⟩, step149658⟩, True.intro⟩, step149659⟩, step149660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42319 : Forces 13 101 9 [1,8,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87580
  decide +kernel

theorem step42320 : Forces 13 101 9 [1,0,6,8,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step87581 : Forces 13 101 10 [1,0,6,0,4,8,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step228279 : Forces 13 101 12 [1,9,6,0,4,8,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228280 : Forces 13 101 12 [1,9,6,11,4,8,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step389362 : Forces 13 101 14 [1,9,6,0,4,8,11,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389363 : Forces 13 101 14 [1,9,6,13,4,8,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425580 : Forces 13 101 15 [1,9,6,0,4,8,11,7,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425581 : Forces 13 101 15 [1,9,6,14,4,8,11,7,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step425582 : Forces 13 101 15 [1,9,6,0,4,8,11,7,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389364 : Forces 13 101 14 [1,9,6,0,4,8,11,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step425580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389365 : Forces 13 101 14 [1,9,6,0,4,8,11,7,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321773 : Forces 13 101 13 [1,9,6,0,4,8,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step389362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389364⟩, step389365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228281 : Forces 13 101 12 [1,9,6,0,4,8,11,7,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321773
  decide +kernel

theorem step389366 : Forces 13 101 14 [1,9,6,0,4,8,0,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389367 : Forces 13 101 14 [1,9,6,13,4,8,0,7,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step425583 : Forces 13 101 15 [1,9,6,0,4,8,13,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425584 : Forces 13 101 15 [1,9,6,14,4,8,13,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step425585 : Forces 13 101 15 [1,9,6,0,4,8,13,7,11,14,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step389368 : Forces 13 101 14 [1,9,6,0,4,8,13,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step425583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389369 : Forces 13 101 14 [1,9,6,0,4,8,0,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321774 : Forces 13 101 13 [1,9,6,0,4,8,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step389366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389367⟩, True.intro⟩, True.intro⟩, step389368⟩, True.intro⟩, True.intro⟩, step389369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228282 : Forces 13 101 12 [1,9,6,0,4,8,0,7,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321774
  decide +kernel

theorem step228283 : Forces 13 101 12 [1,9,6,0,4,8,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149661 : Forces 13 101 11 [1,9,6,0,4,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228280⟩, True.intro⟩, True.intro⟩, step228281⟩, True.intro⟩, step228282⟩, step228283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87582 : Forces 13 101 10 [1,9,6,0,4,8,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149661
  decide +kernel

theorem step87583 : Forces 13 101 10 [1,0,6,9,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step149662 : Forces 13 101 11 [1,0,6,0,4,8,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149663 : Forces 13 101 11 [1,10,6,0,4,8,9,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step149664 : Forces 13 101 11 [1,0,6,10,4,8,9,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step149665 : Forces 13 101 11 [1,0,6,0,4,8,9,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228284 : Forces 13 101 12 [1,0,6,0,4,8,9,7,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step228285 : Forces 13 101 12 [1,11,6,0,4,8,9,7,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step228286 : Forces 13 101 12 [1,0,6,11,4,8,9,7,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228287 : Forces 13 101 12 [1,0,6,0,4,8,9,7,11,10,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step149666 : Forces 13 101 11 [1,0,6,0,4,8,9,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step228284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228285⟩, True.intro⟩, step228286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87584 : Forces 13 101 10 [1,0,6,0,4,8,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149663⟩, True.intro⟩, step149664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149665⟩, step149666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149667 : Forces 13 101 11 [1,0,6,0,4,8,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step149668 : Forces 13 101 11 [1,10,6,0,4,8,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step149669 : Forces 13 101 11 [1,0,6,10,4,8,0,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step228288 : Forces 13 101 12 [1,0,6,0,4,8,10,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228289 : Forces 13 101 12 [1,11,6,0,4,8,10,7,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228290 : Forces 13 101 12 [1,0,6,11,4,8,10,7,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step228291 : Forces 13 101 12 [1,0,6,0,4,8,10,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149670 : Forces 13 101 11 [1,0,6,0,4,8,10,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step228288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228289⟩, True.intro⟩, step228290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149671 : Forces 13 101 11 [1,0,6,0,4,8,0,7,9,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87585 : Forces 13 101 10 [1,0,6,0,4,8,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step149667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149668⟩, True.intro⟩, step149669⟩, True.intro⟩, True.intro⟩, step149670⟩, True.intro⟩, True.intro⟩, step149671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87586 : Forces 13 101 10 [1,0,6,0,4,8,0,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42321 : Forces 13 101 9 [1,0,6,0,4,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87582⟩, True.intro⟩, step87583⟩, True.intro⟩, True.intro⟩, step87584⟩, True.intro⟩, step87585⟩, step87586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87587 : Forces 13 101 10 [1,0,6,0,4,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step87588 : Forces 13 101 10 [1,9,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step87589 : Forces 13 101 10 [1,0,6,9,4,0,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step149672 : Forces 13 101 11 [1,0,6,0,4,9,8,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149673 : Forces 13 101 11 [1,10,6,0,4,9,8,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step149674 : Forces 13 101 11 [1,0,6,10,4,9,8,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step149675 : Forces 13 101 11 [1,0,6,0,4,9,8,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149676 : Forces 13 101 11 [1,0,6,0,4,9,8,7,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87590 : Forces 13 101 10 [1,0,6,0,4,9,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149673⟩, True.intro⟩, step149674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149675⟩, step149676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149677 : Forces 13 101 11 [1,0,6,0,4,0,8,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149678 : Forces 13 101 11 [1,10,6,0,4,0,8,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step149679 : Forces 13 101 11 [1,0,6,10,4,0,8,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step228292 : Forces 13 101 12 [1,0,6,0,4,10,8,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228293 : Forces 13 101 12 [1,11,6,0,4,10,8,7,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step228294 : Forces 13 101 12 [1,0,6,11,4,10,8,7,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228295 : Forces 13 101 12 [1,0,6,0,4,10,8,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149680 : Forces 13 101 11 [1,0,6,0,4,10,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step228292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228293⟩, True.intro⟩, step228294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149681 : Forces 13 101 11 [1,0,6,0,4,0,8,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87591 : Forces 13 101 10 [1,0,6,0,4,0,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step149677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149678⟩, True.intro⟩, step149679⟩, True.intro⟩, step149680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149682 : Forces 13 101 11 [1,0,6,0,4,0,8,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step389370 : Forces 13 101 14 [1,10,6,0,4,0,8,7,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step389371 : Forces 13 101 14 [1,10,6,13,4,0,8,7,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step389372 : Forces 13 101 14 [1,10,6,0,4,13,8,7,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step389373 : Forces 13 101 14 [1,10,6,0,4,0,8,7,13,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step321775 : Forces 13 101 13 [1,10,6,0,4,0,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step389370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389371⟩, True.intro⟩, step389372⟩, True.intro⟩, True.intro⟩, step389373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228296 : Forces 13 101 12 [1,10,6,0,4,0,8,7,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321775
  decide +kernel

theorem step149683 : Forces 13 101 11 [1,10,6,0,4,0,8,7,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step228296
  decide +kernel

theorem step149684 : Forces 13 101 11 [1,0,6,10,4,0,8,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149685 : Forces 13 101 11 [1,0,6,0,4,10,8,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step149686 : Forces 13 101 11 [1,0,6,0,4,0,8,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87592 : Forces 13 101 10 [1,0,6,0,4,0,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step149682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149683⟩, True.intro⟩, step149684⟩, True.intro⟩, step149685⟩, True.intro⟩, True.intro⟩, step149686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42322 : Forces 13 101 9 [1,0,6,0,4,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87588⟩, True.intro⟩, step87589⟩, True.intro⟩, step87590⟩, True.intro⟩, True.intro⟩, step87591⟩, step87592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87593 : Forces 13 101 10 [1,0,6,0,4,0,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step87594 : Forces 13 101 10 [1,9,6,0,4,0,0,7,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step87595 : Forces 13 101 10 [1,0,6,9,4,0,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step149687 : Forces 13 101 11 [1,0,6,0,4,9,0,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step321776 : Forces 13 101 13 [1,10,6,0,4,9,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321777 : Forces 13 101 13 [1,10,6,12,4,9,0,7,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step425586 : Forces 13 101 15 [1,10,6,0,4,9,12,7,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425587 : Forces 13 101 15 [1,10,6,14,4,9,12,7,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step425588 : Forces 13 101 15 [1,10,6,0,4,9,12,7,8,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389374 : Forces 13 101 14 [1,10,6,0,4,9,12,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step425586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321778 : Forces 13 101 13 [1,10,6,0,4,9,12,7,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389374
  decide +kernel

theorem step321779 : Forces 13 101 13 [1,10,6,0,4,9,0,7,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228297 : Forces 13 101 12 [1,10,6,0,4,9,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step321776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321777⟩, True.intro⟩, True.intro⟩, step321778⟩, True.intro⟩, True.intro⟩, step321779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149688 : Forces 13 101 11 [1,10,6,0,4,9,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228297
  decide +kernel

theorem step149689 : Forces 13 101 11 [1,0,6,10,4,9,0,7,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228298 : Forces 13 101 12 [1,0,6,0,4,9,10,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228299 : Forces 13 101 12 [1,11,6,0,4,9,10,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228300 : Forces 13 101 12 [1,0,6,11,4,9,10,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step228301 : Forces 13 101 12 [1,0,6,0,4,9,10,7,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149690 : Forces 13 101 11 [1,0,6,0,4,9,10,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step228298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228299⟩, True.intro⟩, step228300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149691 : Forces 13 101 11 [1,0,6,0,4,9,0,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87596 : Forces 13 101 10 [1,0,6,0,4,9,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step149687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149688⟩, True.intro⟩, step149689⟩, True.intro⟩, True.intro⟩, step149690⟩, True.intro⟩, True.intro⟩, step149691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149692 : Forces 13 101 11 [1,0,6,0,4,0,9,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149693 : Forces 13 101 11 [1,10,6,0,4,0,9,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step149694 : Forces 13 101 11 [1,0,6,10,4,0,9,7,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step149695 : Forces 13 101 11 [1,0,6,0,4,10,9,7,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882)] ?_
  decide +kernel

theorem step149696 : Forces 13 101 11 [1,0,6,0,4,0,9,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87597 : Forces 13 101 10 [1,0,6,0,4,0,9,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step149692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149693⟩, True.intro⟩, step149694⟩, True.intro⟩, step149695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87598 : Forces 13 101 10 [1,0,6,0,4,0,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42323 : Forces 13 101 9 [1,0,6,0,4,0,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step87593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87594⟩, True.intro⟩, step87595⟩, True.intro⟩, step87596⟩, step87597⟩, True.intro⟩, True.intro⟩, step87598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87599 : Forces 13 101 10 [1,0,6,0,4,0,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step87600 : Forces 13 101 10 [1,9,6,0,4,0,0,7,0,8,3,2] [] Required := by
  refine priced 9999 [(714,p 0xc98941344831468c41852082902),(715,p 0xa9294113463142908),(1428,p 0x1294913463142108),(714,p 0x39ce)] ?_
  decide +kernel

theorem step87601 : Forces 13 101 10 [1,0,6,9,4,0,0,7,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87602 : Forces 13 101 10 [1,0,6,0,4,9,0,7,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step149697 : Forces 13 101 11 [1,0,6,0,4,0,9,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step149698 : Forces 13 101 11 [1,10,6,0,4,0,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step149699 : Forces 13 101 11 [1,0,6,10,4,0,9,7,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step321780 : Forces 13 101 13 [1,0,6,0,4,10,9,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step321781 : Forces 13 101 13 [1,12,6,0,4,10,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step321782 : Forces 13 101 13 [1,0,6,12,4,10,9,7,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step321783 : Forces 13 101 13 [1,0,6,0,4,10,9,7,12,8,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step228302 : Forces 13 101 12 [1,0,6,0,4,10,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step321780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321781⟩, True.intro⟩, step321782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149700 : Forces 13 101 11 [1,0,6,0,4,10,9,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228302
  decide +kernel

theorem step149701 : Forces 13 101 11 [1,0,6,0,4,0,9,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87603 : Forces 13 101 10 [1,0,6,0,4,0,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step149697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149698⟩, True.intro⟩, step149699⟩, True.intro⟩, step149700⟩, True.intro⟩, True.intro⟩, step149701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87604 : Forces 13 101 10 [1,0,6,0,4,0,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42324 : Forces 13 101 9 [1,0,6,0,4,0,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step87599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87600⟩, True.intro⟩, step87601⟩, True.intro⟩, step87602⟩, step87603⟩, True.intro⟩, step87604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19136 : Forces 13 101 8 [1,0,6,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42319⟩, True.intro⟩, step42320⟩, True.intro⟩, step42321⟩, step42322⟩, True.intro⟩, step42323⟩, step42324⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
