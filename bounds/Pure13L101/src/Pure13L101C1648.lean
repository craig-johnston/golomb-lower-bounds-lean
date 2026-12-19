import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88758 : Forces 13 101 10 [1,6,0,0,0,0,4,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step88759 : Forces 13 101 10 [1,6,9,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c89e58a41842082102),(1428,p 0x1344841c7962108)] ?_
  decide +kernel

theorem step151287 : Forces 13 101 11 [1,6,0,9,0,0,4,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step151288 : Forces 13 101 11 [1,6,10,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x55121071e294a)] ?_
  decide +kernel

theorem step325613 : Forces 13 101 13 [1,6,0,9,10,0,4,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325614 : Forces 13 101 13 [1,6,12,9,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step325615 : Forces 13 101 13 [1,6,0,9,10,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step325616 : Forces 13 101 13 [1,6,0,9,10,0,4,12,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step427073 : Forces 13 101 15 [1,6,0,9,10,0,4,0,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427074 : Forces 13 101 15 [1,6,14,9,10,0,4,0,12,8,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step442536 : Forces 13 101 16 [1,6,0,9,10,14,4,0,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step442537 : Forces 13 101 16 [1,6,15,9,10,14,4,0,12,8,3,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step442538 : Forces 13 101 16 [1,6,0,9,10,14,4,15,12,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step427075 : Forces 13 101 15 [1,6,0,9,10,14,4,0,12,8,3,2] [] Required := by
  refine splitGap ?_ step442536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442539 : Forces 13 101 16 [1,6,0,9,10,0,4,14,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442540 : Forces 13 101 16 [1,6,15,9,10,0,4,14,12,8,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step442541 : Forces 13 101 16 [1,6,0,9,10,15,4,14,12,8,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step427076 : Forces 13 101 15 [1,6,0,9,10,0,4,14,12,8,3,2] [] Required := by
  refine splitGap ?_ step442539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442540⟩, True.intro⟩, True.intro⟩, step442541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392090 : Forces 13 101 14 [1,6,0,9,10,0,4,0,12,8,3,2] [] Required := by
  refine splitGap ?_ step427073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427074⟩, True.intro⟩, True.intro⟩, step427075⟩, True.intro⟩, step427076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325617 : Forces 13 101 13 [1,6,0,9,10,0,4,0,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step392090
  decide +kernel

theorem step231305 : Forces 13 101 12 [1,6,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step325613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325614⟩, True.intro⟩, True.intro⟩, step325615⟩, True.intro⟩, step325616⟩, step325617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151289 : Forces 13 101 11 [1,6,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step231305
  decide +kernel

theorem step151290 : Forces 13 101 11 [1,6,0,9,0,10,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step151291 : Forces 13 101 11 [1,6,0,9,0,0,4,10,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x4a523c529418c6),(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step151292 : Forces 13 101 11 [1,6,0,9,0,0,4,0,10,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step88760 : Forces 13 101 10 [1,6,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step151287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151288⟩, True.intro⟩, step151289⟩, step151290⟩, True.intro⟩, step151291⟩, step151292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151293 : Forces 13 101 11 [1,6,0,0,9,0,4,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step151294 : Forces 13 101 11 [1,6,10,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step325618 : Forces 13 101 13 [1,6,0,10,9,0,4,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325619 : Forces 13 101 13 [1,6,12,10,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step325620 : Forces 13 101 13 [1,6,0,10,9,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step325621 : Forces 13 101 13 [1,6,0,10,9,0,4,12,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step427077 : Forces 13 101 15 [1,6,0,10,9,0,4,0,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427078 : Forces 13 101 15 [1,6,14,10,9,0,4,0,12,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step427079 : Forces 13 101 15 [1,6,0,10,9,14,4,0,12,8,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step442542 : Forces 13 101 16 [1,6,0,10,9,0,4,14,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442543 : Forces 13 101 16 [1,6,15,10,9,0,4,14,12,8,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step442544 : Forces 13 101 16 [1,6,0,10,9,15,4,14,12,8,3,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step427080 : Forces 13 101 15 [1,6,0,10,9,0,4,14,12,8,3,2] [] Required := by
  refine splitGap ?_ step442542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442543⟩, True.intro⟩, True.intro⟩, step442544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392091 : Forces 13 101 14 [1,6,0,10,9,0,4,0,12,8,3,2] [] Required := by
  refine splitGap ?_ step427077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427078⟩, True.intro⟩, True.intro⟩, step427079⟩, True.intro⟩, step427080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325622 : Forces 13 101 13 [1,6,0,10,9,0,4,0,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step392091
  decide +kernel

theorem step231306 : Forces 13 101 12 [1,6,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step325618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325619⟩, True.intro⟩, True.intro⟩, step325620⟩, True.intro⟩, step325621⟩, step325622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151295 : Forces 13 101 11 [1,6,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step231306
  decide +kernel

theorem step151296 : Forces 13 101 11 [1,6,0,0,9,10,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step151297 : Forces 13 101 11 [1,6,0,0,9,0,4,10,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x4a521cc61218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step151298 : Forces 13 101 11 [1,6,0,0,9,0,4,0,10,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88761 : Forces 13 101 10 [1,6,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step151293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151294⟩, step151295⟩, True.intro⟩, step151296⟩, True.intro⟩, step151297⟩, step151298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88762 : Forces 13 101 10 [1,6,0,0,0,9,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88763 : Forces 13 101 10 [1,6,0,0,0,0,4,9,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step88764 : Forces 13 101 10 [1,6,0,0,0,0,4,0,9,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step42792 : Forces 13 101 9 [1,6,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step88758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88759⟩, step88760⟩, step88761⟩, step88762⟩, True.intro⟩, step88763⟩, step88764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19245 : Forces 13 101 8 [1,0,6,0,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step88765 : Forces 13 101 10 [1,7,6,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step88766 : Forces 13 101 10 [1,7,6,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step151299 : Forces 13 101 11 [1,7,6,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step151300 : Forces 13 101 11 [1,7,6,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step151301 : Forces 13 101 11 [1,7,6,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step151302 : Forces 13 101 11 [1,7,6,0,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step231307 : Forces 13 101 12 [1,7,6,0,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325623 : Forces 13 101 13 [1,7,6,11,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325624 : Forces 13 101 13 [1,7,6,11,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325625 : Forces 13 101 13 [1,7,6,11,9,0,4,12,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step325626 : Forces 13 101 13 [1,7,6,11,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231308 : Forces 13 101 12 [1,7,6,11,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325624⟩, True.intro⟩, step325625⟩, True.intro⟩, step325626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325627 : Forces 13 101 13 [1,7,6,0,9,11,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325628 : Forces 13 101 13 [1,7,6,12,9,11,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step450382 : Forces 13 101 18 [1,7,6,0,9,11,4,12,10,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450383 : Forces 13 101 18 [1,7,6,17,9,11,4,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450384 : Forces 13 101 18 [1,7,6,0,9,11,4,12,10,17,3,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step448699 : Forces 13 101 17 [1,7,6,0,9,11,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step450382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442545 : Forces 13 101 16 [1,7,6,0,9,11,4,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step448699
  decide +kernel

theorem step427081 : Forces 13 101 15 [1,7,6,0,9,11,4,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step442545
  decide +kernel

theorem step392092 : Forces 13 101 14 [1,7,6,0,9,11,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427081
  decide +kernel

theorem step325629 : Forces 13 101 13 [1,7,6,0,9,11,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step392092
  decide +kernel

theorem step325630 : Forces 13 101 13 [1,7,6,0,9,11,4,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231309 : Forces 13 101 12 [1,7,6,0,9,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325629⟩, True.intro⟩, step325630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325631 : Forces 13 101 13 [1,7,6,0,9,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325632 : Forces 13 101 13 [1,7,6,12,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325633 : Forces 13 101 13 [1,7,6,0,9,12,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325634 : Forces 13 101 13 [1,7,6,0,9,0,4,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231310 : Forces 13 101 12 [1,7,6,0,9,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325632⟩, True.intro⟩, step325633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231311 : Forces 13 101 12 [1,7,6,0,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step151303 : Forces 13 101 11 [1,7,6,0,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231308⟩, True.intro⟩, step231309⟩, True.intro⟩, step231310⟩, True.intro⟩, step231311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151304 : Forces 13 101 11 [1,7,6,0,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step88767 : Forces 13 101 10 [1,7,6,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151300⟩, True.intro⟩, step151301⟩, True.intro⟩, step151302⟩, step151303⟩, step151304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88768 : Forces 13 101 10 [1,7,6,0,0,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step88769 : Forces 13 101 10 [1,7,6,0,0,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step151305 : Forces 13 101 11 [1,7,6,0,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step231312 : Forces 13 101 12 [1,7,6,10,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325635 : Forces 13 101 13 [1,7,6,10,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325636 : Forces 13 101 13 [1,7,6,10,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step325637 : Forces 13 101 13 [1,7,6,10,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325638 : Forces 13 101 13 [1,7,6,10,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step231313 : Forces 13 101 12 [1,7,6,10,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325636⟩, True.intro⟩, step325637⟩, True.intro⟩, step325638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231314 : Forces 13 101 12 [1,7,6,10,0,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c52902946),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step231315 : Forces 13 101 12 [1,7,6,10,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step231316 : Forces 13 101 12 [1,7,6,10,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151306 : Forces 13 101 11 [1,7,6,10,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231313⟩, step231314⟩, True.intro⟩, step231315⟩, True.intro⟩, step231316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231317 : Forces 13 101 12 [1,7,6,0,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325639 : Forces 13 101 13 [1,7,6,11,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325640 : Forces 13 101 13 [1,7,6,11,10,12,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step325641 : Forces 13 101 13 [1,7,6,11,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325642 : Forces 13 101 13 [1,7,6,11,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231318 : Forces 13 101 12 [1,7,6,11,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325640⟩, True.intro⟩, step325641⟩, True.intro⟩, step325642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325643 : Forces 13 101 13 [1,7,6,0,10,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325644 : Forces 13 101 13 [1,7,6,12,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325645 : Forces 13 101 13 [1,7,6,0,10,11,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325646 : Forces 13 101 13 [1,7,6,0,10,11,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231319 : Forces 13 101 12 [1,7,6,0,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325645⟩, True.intro⟩, step325646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325647 : Forces 13 101 13 [1,7,6,0,10,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step448700 : Forces 13 101 17 [1,7,6,12,10,0,4,11,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step448701 : Forces 13 101 17 [1,7,6,12,10,16,4,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step448702 : Forces 13 101 17 [1,7,6,12,10,0,4,11,9,16,3,2] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step442546 : Forces 13 101 16 [1,7,6,12,10,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step448700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427082 : Forces 13 101 15 [1,7,6,12,10,0,4,11,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442546
  decide +kernel

theorem step392093 : Forces 13 101 14 [1,7,6,12,10,0,4,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427082
  decide +kernel

theorem step325648 : Forces 13 101 13 [1,7,6,12,10,0,4,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step392093
  decide +kernel

theorem step450385 : Forces 13 101 18 [1,7,6,0,10,12,4,11,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450386 : Forces 13 101 18 [1,7,6,17,10,12,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step450387 : Forces 13 101 18 [1,7,6,0,10,12,4,11,9,17,3,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step448703 : Forces 13 101 17 [1,7,6,0,10,12,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step450385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442547 : Forces 13 101 16 [1,7,6,0,10,12,4,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448703
  decide +kernel

theorem step427083 : Forces 13 101 15 [1,7,6,0,10,12,4,11,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442547
  decide +kernel

theorem step392094 : Forces 13 101 14 [1,7,6,0,10,12,4,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427083
  decide +kernel

theorem step325649 : Forces 13 101 13 [1,7,6,0,10,12,4,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step392094
  decide +kernel

theorem step325650 : Forces 13 101 13 [1,7,6,0,10,0,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231320 : Forces 13 101 12 [1,7,6,0,10,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325648⟩, True.intro⟩, step325649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231321 : Forces 13 101 12 [1,7,6,0,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step151307 : Forces 13 101 11 [1,7,6,0,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231318⟩, True.intro⟩, step231319⟩, True.intro⟩, step231320⟩, True.intro⟩, step231321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151308 : Forces 13 101 11 [1,7,6,0,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step151309 : Forces 13 101 11 [1,7,6,0,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step151310 : Forces 13 101 11 [1,7,6,0,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step88770 : Forces 13 101 10 [1,7,6,0,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151306⟩, step151307⟩, step151308⟩, True.intro⟩, step151309⟩, True.intro⟩, step151310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88771 : Forces 13 101 10 [1,7,6,0,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step42793 : Forces 13 101 9 [1,7,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88766⟩, step88767⟩, step88768⟩, True.intro⟩, step88769⟩, step88770⟩, step88771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19246 : Forces 13 101 8 [1,7,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42793
  decide +kernel

theorem step42794 : Forces 13 101 9 [1,0,6,7,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42795 : Forces 13 101 9 [1,8,6,7,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step42796 : Forces 13 101 9 [1,0,6,7,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 200 [(8,p 0x32cb2620e4c831441881cc3162882),(2,p 0x32caa4a0e448314398818c3162882),(13,p 0x19653250722398a18c4162882),(4,p 0x329a2420e1cc60e1882)] ?_
  decide +kernel

theorem step88772 : Forces 13 101 10 [1,0,6,7,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88773 : Forces 13 101 10 [1,9,6,7,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6594c941c420c3c62902946),(1,p 0x329a6420e21061a2948),(1,p 0x4a52)] ?_
  decide +kernel

theorem step88774 : Forces 13 101 10 [1,0,6,7,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88775 : Forces 13 101 10 [1,0,6,7,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step88776 : Forces 13 101 10 [1,0,6,7,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88777 : Forces 13 101 10 [1,0,6,7,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42797 : Forces 13 101 9 [1,0,6,7,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88773⟩, True.intro⟩, True.intro⟩, step88774⟩, True.intro⟩, True.intro⟩, step88775⟩, step88776⟩, step88777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88778 : Forces 13 101 10 [1,0,6,7,0,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step88779 : Forces 13 101 10 [1,9,6,7,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step151311 : Forces 13 101 11 [1,0,6,7,9,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151312 : Forces 13 101 11 [1,10,6,7,9,0,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step151313 : Forces 13 101 11 [1,0,6,7,9,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151314 : Forces 13 101 11 [1,0,6,7,9,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151315 : Forces 13 101 11 [1,0,6,7,9,0,4,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88780 : Forces 13 101 10 [1,0,6,7,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151313⟩, True.intro⟩, True.intro⟩, step151314⟩, step151315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88781 : Forces 13 101 10 [1,0,6,7,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step151316 : Forces 13 101 11 [1,0,6,7,0,0,4,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151317 : Forces 13 101 11 [1,10,6,7,0,0,4,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step151318 : Forces 13 101 11 [1,0,6,7,10,0,4,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step231322 : Forces 13 101 12 [1,0,6,7,0,10,4,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step231323 : Forces 13 101 12 [1,11,6,7,0,10,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step231324 : Forces 13 101 12 [1,0,6,7,11,10,4,8,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step231325 : Forces 13 101 12 [1,0,6,7,0,10,4,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151319 : Forces 13 101 11 [1,0,6,7,0,10,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step231322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231323⟩, True.intro⟩, True.intro⟩, step231324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151320 : Forces 13 101 11 [1,0,6,7,0,0,4,8,9,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88782 : Forces 13 101 10 [1,0,6,7,0,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step151316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151317⟩, True.intro⟩, True.intro⟩, step151318⟩, step151319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88783 : Forces 13 101 10 [1,0,6,7,0,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42798 : Forces 13 101 9 [1,0,6,7,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88779⟩, True.intro⟩, True.intro⟩, step88780⟩, step88781⟩, True.intro⟩, True.intro⟩, step88782⟩, step88783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88784 : Forces 13 101 10 [1,0,6,7,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step88785 : Forces 13 101 10 [1,9,6,7,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step88786 : Forces 13 101 10 [1,0,6,7,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step88787 : Forces 13 101 10 [1,0,6,7,0,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step88788 : Forces 13 101 10 [1,0,6,7,0,0,4,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step88789 : Forces 13 101 10 [1,0,6,7,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42799 : Forces 13 101 9 [1,0,6,7,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88785⟩, True.intro⟩, True.intro⟩, step88786⟩, step88787⟩, True.intro⟩, step88788⟩, True.intro⟩, step88789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42800 : Forces 13 101 9 [1,0,6,7,0,0,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19247 : Forces 13 101 8 [1,0,6,7,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42795⟩, True.intro⟩, True.intro⟩, step42796⟩, step42797⟩, True.intro⟩, step42798⟩, step42799⟩, step42800⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
