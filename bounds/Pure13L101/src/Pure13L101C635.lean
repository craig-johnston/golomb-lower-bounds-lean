import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64315 : Forces 13 101 10 [1,7,4,0,0,0,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step64316 : Forces 13 101 10 [1,7,4,9,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step118566 : Forces 13 101 11 [1,7,4,0,9,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step118567 : Forces 13 101 11 [1,7,4,10,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step118568 : Forces 13 101 11 [1,7,4,0,9,10,6,0,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174d12107122106)] ?_
  decide +kernel

theorem step118569 : Forces 13 101 11 [1,7,4,0,9,0,6,10,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step118570 : Forces 13 101 11 [1,7,4,0,9,0,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step118571 : Forces 13 101 11 [1,7,4,0,9,0,6,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step64317 : Forces 13 101 10 [1,7,4,0,9,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118567⟩, True.intro⟩, step118568⟩, True.intro⟩, step118569⟩, step118570⟩, step118571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64318 : Forces 13 101 10 [1,7,4,0,0,9,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e58a41842082102),(1428,p 0x5d32108162108),(1429,p 0x4c8420294a)] ?_
  decide +kernel

theorem step64319 : Forces 13 101 10 [1,7,4,0,0,0,6,9,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x6494a46962108),(6667,p 0x94a46962108)] ?_
  decide +kernel

theorem step64320 : Forces 13 101 10 [1,7,4,0,0,0,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x3262924c941c89e58a41842082102),(1428,p 0x14a5084206962108),(1429,p 0x21081a294a)] ?_
  decide +kernel

theorem step64321 : Forces 13 101 10 [1,7,4,0,0,0,6,0,0,9,2,3] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step30378 : Forces 13 101 9 [1,7,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64316⟩, step64317⟩, step64318⟩, True.intro⟩, step64319⟩, step64320⟩, step64321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13966 : Forces 13 101 8 [1,7,4,0,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30378
  decide +kernel

theorem step30379 : Forces 13 101 9 [1,0,4,7,0,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step30380 : Forces 13 101 9 [1,8,4,7,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0xcb299283913c52902946),(1,p 0x174d121071e294a),(1,p 0x1321081a294a)] ?_
  decide +kernel

theorem step30381 : Forces 13 101 9 [1,0,4,7,8,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30382 : Forces 13 101 9 [1,0,4,7,0,8,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e21061e314814a3122082)] ?_
  decide +kernel

theorem step64322 : Forces 13 101 10 [1,0,4,7,0,0,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64323 : Forces 13 101 10 [1,9,4,7,0,0,6,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64324 : Forces 13 101 10 [1,0,4,7,9,0,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118572 : Forces 13 101 11 [1,0,4,7,0,9,6,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118573 : Forces 13 101 11 [1,10,4,7,0,9,6,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118574 : Forces 13 101 11 [1,0,4,7,10,9,6,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step118575 : Forces 13 101 11 [1,0,4,7,0,9,6,8,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118576 : Forces 13 101 11 [1,0,4,7,0,9,6,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64325 : Forces 13 101 10 [1,0,4,7,0,9,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step118572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118573⟩, True.intro⟩, True.intro⟩, step118574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118575⟩, step118576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64326 : Forces 13 101 10 [1,0,4,7,0,0,6,8,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c9a239481ca3162882),(3,p 0x64b52489a294814a3122082),(1,p 0xc52889a294814a3122082),(2,p 0x318c)] ?_
  decide +kernel

theorem step64327 : Forces 13 101 10 [1,0,4,7,0,0,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30383 : Forces 13 101 9 [1,0,4,7,0,0,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64323⟩, True.intro⟩, True.intro⟩, step64324⟩, step64325⟩, True.intro⟩, True.intro⟩, step64326⟩, step64327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30384 : Forces 13 101 9 [1,0,4,7,0,0,6,0,8,0,2,3] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step30385 : Forces 13 101 9 [1,0,4,7,0,0,6,0,0,8,2,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c41c9a239481ca3162882),(322,p 0x195c941c89e314814a3122082),(484,p 0x194c841c89e314814a3122082),(484,p 0x9a2420e3cb14a40e1882),(322,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step13967 : Forces 13 101 8 [1,0,4,7,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30380⟩, True.intro⟩, True.intro⟩, step30381⟩, step30382⟩, True.intro⟩, step30383⟩, step30384⟩, step30385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30386 : Forces 13 101 9 [1,0,4,0,7,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step118577 : Forces 13 101 11 [1,8,4,0,7,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step118578 : Forces 13 101 11 [1,8,4,10,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step188766 : Forces 13 101 12 [1,8,4,0,7,10,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step188767 : Forces 13 101 12 [1,8,4,11,7,10,6,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step188768 : Forces 13 101 12 [1,8,4,0,7,10,6,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step410280 : Forces 13 101 15 [1,8,4,0,7,10,6,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410281 : Forces 13 101 15 [1,8,4,14,7,10,6,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434921 : Forces 13 101 16 [1,8,4,0,7,10,6,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434922 : Forces 13 101 16 [1,8,4,15,7,10,6,14,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x326292)] ?_
  decide +kernel

theorem step434923 : Forces 13 101 16 [1,8,4,0,7,10,6,14,11,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410282 : Forces 13 101 15 [1,8,4,0,7,10,6,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step434921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410283 : Forces 13 101 15 [1,8,4,0,7,10,6,0,11,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361589 : Forces 13 101 14 [1,8,4,0,7,10,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step410280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410282⟩, True.intro⟩, step410283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276312 : Forces 13 101 13 [1,8,4,0,7,10,6,0,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361589
  decide +kernel

theorem step188769 : Forces 13 101 12 [1,8,4,0,7,10,6,0,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276312
  decide +kernel

theorem step188770 : Forces 13 101 12 [1,8,4,0,7,10,6,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118579 : Forces 13 101 11 [1,8,4,0,7,10,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step188766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188768⟩, step188769⟩, step188770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188771 : Forces 13 101 12 [1,8,4,0,7,0,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188772 : Forces 13 101 12 [1,8,4,11,7,0,6,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step188773 : Forces 13 101 12 [1,8,4,0,7,11,6,10,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x172529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step410284 : Forces 13 101 15 [1,8,4,0,7,0,6,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410285 : Forces 13 101 15 [1,8,4,14,7,0,6,10,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step410286 : Forces 13 101 15 [1,8,4,0,7,14,6,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410287 : Forces 13 101 15 [1,8,4,0,7,0,6,10,11,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step361590 : Forces 13 101 14 [1,8,4,0,7,0,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step410284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410285⟩, True.intro⟩, step410286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276313 : Forces 13 101 13 [1,8,4,0,7,0,6,10,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361590
  decide +kernel

theorem step188774 : Forces 13 101 12 [1,8,4,0,7,0,6,10,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276313
  decide +kernel

theorem step188775 : Forces 13 101 12 [1,8,4,0,7,0,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118580 : Forces 13 101 11 [1,8,4,0,7,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step188771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188772⟩, True.intro⟩, step188773⟩, True.intro⟩, True.intro⟩, step188774⟩, step188775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188776 : Forces 13 101 12 [1,8,4,0,7,0,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188777 : Forces 13 101 12 [1,8,4,11,7,0,6,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step410288 : Forces 13 101 15 [1,8,4,0,7,11,6,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410289 : Forces 13 101 15 [1,8,4,14,7,11,6,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step410290 : Forces 13 101 15 [1,8,4,0,7,11,6,14,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step410291 : Forces 13 101 15 [1,8,4,0,7,11,6,0,10,14,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step361591 : Forces 13 101 14 [1,8,4,0,7,11,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step410288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410290⟩, True.intro⟩, step410291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276314 : Forces 13 101 13 [1,8,4,0,7,11,6,0,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361591
  decide +kernel

theorem step188778 : Forces 13 101 12 [1,8,4,0,7,11,6,0,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276314
  decide +kernel

theorem step410292 : Forces 13 101 15 [1,8,4,0,7,0,6,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410293 : Forces 13 101 15 [1,8,4,14,7,0,6,11,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step410294 : Forces 13 101 15 [1,8,4,0,7,14,6,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step434924 : Forces 13 101 16 [1,8,4,0,7,0,6,11,10,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434925 : Forces 13 101 16 [1,8,4,15,7,0,6,11,10,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step434926 : Forces 13 101 16 [1,8,4,0,7,15,6,11,10,14,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step410295 : Forces 13 101 15 [1,8,4,0,7,0,6,11,10,14,2,3] [] Required := by
  refine splitGap ?_ step434924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434925⟩, True.intro⟩, step434926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361592 : Forces 13 101 14 [1,8,4,0,7,0,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step410292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410293⟩, True.intro⟩, step410294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276315 : Forces 13 101 13 [1,8,4,0,7,0,6,11,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361592
  decide +kernel

theorem step188779 : Forces 13 101 12 [1,8,4,0,7,0,6,11,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276315
  decide +kernel

theorem step188780 : Forces 13 101 12 [1,8,4,0,7,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118581 : Forces 13 101 11 [1,8,4,0,7,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step188776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188777⟩, True.intro⟩, step188778⟩, True.intro⟩, step188779⟩, True.intro⟩, step188780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118582 : Forces 13 101 11 [1,8,4,0,7,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64328 : Forces 13 101 10 [1,8,4,0,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118578⟩, True.intro⟩, step118579⟩, True.intro⟩, step118580⟩, step118581⟩, step118582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30387 : Forces 13 101 9 [1,8,4,0,7,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64328
  decide +kernel

theorem step30388 : Forces 13 101 9 [1,0,4,8,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step64329 : Forces 13 101 10 [1,0,4,0,7,8,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64330 : Forces 13 101 10 [1,9,4,0,7,8,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step64331 : Forces 13 101 10 [1,0,4,9,7,8,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step64332 : Forces 13 101 10 [1,0,4,0,7,8,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118583 : Forces 13 101 11 [1,0,4,0,7,8,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118584 : Forces 13 101 11 [1,10,4,0,7,8,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118585 : Forces 13 101 11 [1,0,4,10,7,8,6,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step188781 : Forces 13 101 12 [1,0,4,0,7,8,6,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188782 : Forces 13 101 12 [1,11,4,0,7,8,6,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188783 : Forces 13 101 12 [1,0,4,11,7,8,6,10,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step188784 : Forces 13 101 12 [1,0,4,0,7,8,6,10,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118586 : Forces 13 101 11 [1,0,4,0,7,8,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188782⟩, True.intro⟩, step188783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118587 : Forces 13 101 11 [1,0,4,0,7,8,6,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64333 : Forces 13 101 10 [1,0,4,0,7,8,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118584⟩, True.intro⟩, step118585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118586⟩, True.intro⟩, step118587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64334 : Forces 13 101 10 [1,0,4,0,7,8,6,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30389 : Forces 13 101 9 [1,0,4,0,7,8,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64330⟩, True.intro⟩, step64331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64332⟩, step64333⟩, step64334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64335 : Forces 13 101 10 [1,0,4,0,7,0,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step64336 : Forces 13 101 10 [1,9,4,0,7,0,6,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64337 : Forces 13 101 10 [1,0,4,9,7,0,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118588 : Forces 13 101 11 [1,0,4,0,7,9,6,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118589 : Forces 13 101 11 [1,10,4,0,7,9,6,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118590 : Forces 13 101 11 [1,0,4,10,7,9,6,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118591 : Forces 13 101 11 [1,0,4,0,7,9,6,8,10,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x326292314818a38f1c83162882),(1666,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step118592 : Forces 13 101 11 [1,0,4,0,7,9,6,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64338 : Forces 13 101 10 [1,0,4,0,7,9,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step118588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118589⟩, True.intro⟩, step118590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118591⟩, step118592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118593 : Forces 13 101 11 [1,0,4,0,7,0,6,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118594 : Forces 13 101 11 [1,10,4,0,7,0,6,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118595 : Forces 13 101 11 [1,0,4,10,7,0,6,8,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step118596 : Forces 13 101 11 [1,0,4,0,7,10,6,8,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118597 : Forces 13 101 11 [1,0,4,0,7,0,6,8,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64339 : Forces 13 101 10 [1,0,4,0,7,0,6,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118594⟩, True.intro⟩, step118595⟩, True.intro⟩, step118596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64340 : Forces 13 101 10 [1,0,4,0,7,0,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30390 : Forces 13 101 9 [1,0,4,0,7,0,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64336⟩, True.intro⟩, step64337⟩, True.intro⟩, step64338⟩, True.intro⟩, True.intro⟩, step64339⟩, step64340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64341 : Forces 13 101 10 [1,0,4,0,7,0,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188785 : Forces 13 101 12 [1,9,4,0,7,0,6,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188786 : Forces 13 101 12 [1,9,4,11,7,0,6,0,8,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step276316 : Forces 13 101 13 [1,9,4,0,7,11,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276317 : Forces 13 101 13 [1,9,4,12,7,11,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276318 : Forces 13 101 13 [1,9,4,0,7,11,6,12,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step276319 : Forces 13 101 13 [1,9,4,0,7,11,6,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step188787 : Forces 13 101 12 [1,9,4,0,7,11,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276318⟩, True.intro⟩, step276319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276320 : Forces 13 101 13 [1,9,4,0,7,0,6,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276321 : Forces 13 101 13 [1,9,4,12,7,0,6,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step276322 : Forces 13 101 13 [1,9,4,0,7,12,6,11,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step276323 : Forces 13 101 13 [1,9,4,0,7,0,6,11,8,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step188788 : Forces 13 101 12 [1,9,4,0,7,0,6,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step276320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276321⟩, True.intro⟩, step276322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188789 : Forces 13 101 12 [1,9,4,0,7,0,6,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118598 : Forces 13 101 11 [1,9,4,0,7,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step188785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188786⟩, True.intro⟩, step188787⟩, True.intro⟩, step188788⟩, True.intro⟩, step188789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64342 : Forces 13 101 10 [1,9,4,0,7,0,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118598
  decide +kernel

theorem step64343 : Forces 13 101 10 [1,0,4,9,7,0,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118599 : Forces 13 101 11 [1,0,4,0,7,9,6,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118600 : Forces 13 101 11 [1,10,4,0,7,9,6,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118601 : Forces 13 101 11 [1,0,4,10,7,9,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118602 : Forces 13 101 11 [1,0,4,0,7,9,6,10,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118603 : Forces 13 101 11 [1,0,4,0,7,9,6,0,8,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64344 : Forces 13 101 10 [1,0,4,0,7,9,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118600⟩, True.intro⟩, step118601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118602⟩, True.intro⟩, step118603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118604 : Forces 13 101 11 [1,0,4,0,7,0,6,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118605 : Forces 13 101 11 [1,10,4,0,7,0,6,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118606 : Forces 13 101 11 [1,0,4,10,7,0,6,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step118607 : Forces 13 101 11 [1,0,4,0,7,10,6,9,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118608 : Forces 13 101 11 [1,0,4,0,7,0,6,9,8,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64345 : Forces 13 101 10 [1,0,4,0,7,0,6,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118605⟩, True.intro⟩, step118606⟩, True.intro⟩, step118607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64346 : Forces 13 101 10 [1,0,4,0,7,0,6,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30391 : Forces 13 101 9 [1,0,4,0,7,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64342⟩, True.intro⟩, step64343⟩, True.intro⟩, step64344⟩, True.intro⟩, step64345⟩, True.intro⟩, step64346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64347 : Forces 13 101 10 [1,0,4,0,7,0,6,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step64348 : Forces 13 101 10 [1,9,4,0,7,0,6,0,0,8,2,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step64349 : Forces 13 101 10 [1,0,4,9,7,0,6,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step64350 : Forces 13 101 10 [1,0,4,0,7,9,6,0,0,8,2,3] [] Required := by
  refine priced 10001 [(937,p 0x653210710830d14830e1882),(313,p 0x5d3210710830d14830e1882),(938,p 0x5d3210710830b10830e1882),(312,p 0x4d1210710830b10830e1882)] ?_
  decide +kernel

theorem step188790 : Forces 13 101 12 [1,0,4,0,7,0,6,9,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188791 : Forces 13 101 12 [1,11,4,0,7,0,6,9,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step188792 : Forces 13 101 12 [1,0,4,11,7,0,6,9,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step188793 : Forces 13 101 12 [1,0,4,0,7,11,6,9,0,8,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step188794 : Forces 13 101 12 [1,0,4,0,7,0,6,9,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118609 : Forces 13 101 11 [1,0,4,0,7,0,6,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step188790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188791⟩, True.intro⟩, step188792⟩, True.intro⟩, step188793⟩, True.intro⟩, True.intro⟩, step188794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64351 : Forces 13 101 10 [1,0,4,0,7,0,6,9,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118609
  decide +kernel

theorem step64352 : Forces 13 101 10 [1,0,4,0,7,0,6,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30392 : Forces 13 101 9 [1,0,4,0,7,0,6,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step64347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64348⟩, True.intro⟩, step64349⟩, True.intro⟩, step64350⟩, True.intro⟩, step64351⟩, step64352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13968 : Forces 13 101 8 [1,0,4,0,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30387⟩, True.intro⟩, step30388⟩, True.intro⟩, step30389⟩, True.intro⟩, step30390⟩, step30391⟩, step30392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30393 : Forces 13 101 9 [1,0,4,0,0,7,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step30394 : Forces 13 101 9 [1,8,4,0,0,7,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step64353 : Forces 13 101 10 [1,0,4,8,0,7,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step64354 : Forces 13 101 10 [1,9,4,8,0,7,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64355 : Forces 13 101 10 [1,0,4,8,9,7,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step118610 : Forces 13 101 11 [1,0,4,8,0,7,6,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118611 : Forces 13 101 11 [1,10,4,8,0,7,6,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118612 : Forces 13 101 11 [1,0,4,8,10,7,6,9,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step118613 : Forces 13 101 11 [1,0,4,8,0,7,6,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118614 : Forces 13 101 11 [1,0,4,8,0,7,6,9,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64356 : Forces 13 101 10 [1,0,4,8,0,7,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118611⟩, True.intro⟩, True.intro⟩, step118612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118613⟩, step118614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64357 : Forces 13 101 10 [1,0,4,8,0,7,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step64358 : Forces 13 101 10 [1,0,4,8,0,7,6,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e21061e314818a3122082),(1,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30395 : Forces 13 101 9 [1,0,4,8,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64354⟩, True.intro⟩, True.intro⟩, step64355⟩, True.intro⟩, True.intro⟩, step64356⟩, step64357⟩, step64358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64359 : Forces 13 101 10 [1,0,4,0,8,7,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64360 : Forces 13 101 10 [1,9,4,0,8,7,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64361 : Forces 13 101 10 [1,0,4,9,8,7,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64362 : Forces 13 101 10 [1,0,4,0,8,7,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118615 : Forces 13 101 11 [1,0,4,0,8,7,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118616 : Forces 13 101 11 [1,10,4,0,8,7,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118617 : Forces 13 101 11 [1,0,4,10,8,7,6,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step188795 : Forces 13 101 12 [1,0,4,0,8,7,6,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188796 : Forces 13 101 12 [1,11,4,0,8,7,6,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188797 : Forces 13 101 12 [1,0,4,11,8,7,6,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step188798 : Forces 13 101 12 [1,0,4,0,8,7,6,10,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118618 : Forces 13 101 11 [1,0,4,0,8,7,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188796⟩, True.intro⟩, step188797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118619 : Forces 13 101 11 [1,0,4,0,8,7,6,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64363 : Forces 13 101 10 [1,0,4,0,8,7,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118616⟩, True.intro⟩, step118617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118618⟩, True.intro⟩, step118619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64364 : Forces 13 101 10 [1,0,4,0,8,7,6,0,0,9,2,3] [] Required := by
  refine priced 10001 [(937,p 0x653210710830d14830e1882),(313,p 0x5d3210710830d14830e1882),(938,p 0x5d3210710830b10830e1882),(312,p 0x4d1210710830b10830e1882)] ?_
  decide +kernel

theorem step30396 : Forces 13 101 9 [1,0,4,0,8,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64360⟩, True.intro⟩, step64361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64362⟩, step64363⟩, step64364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64365 : Forces 13 101 10 [1,0,4,0,0,7,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64366 : Forces 13 101 10 [1,9,4,0,0,7,6,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64367 : Forces 13 101 10 [1,0,4,9,0,7,6,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64368 : Forces 13 101 10 [1,0,4,0,9,7,6,8,0,0,2,3] [] Required := by
  refine priced 10002 [(217,p 0x1964c4a0624e2d2612929320831e3882),(218,p 0x1964c4a0624e2d261292911c831a3082),(1304,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step118620 : Forces 13 101 11 [1,0,4,0,0,7,6,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118621 : Forces 13 101 11 [1,10,4,0,0,7,6,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118622 : Forces 13 101 11 [1,0,4,10,0,7,6,8,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118623 : Forces 13 101 11 [1,0,4,0,10,7,6,8,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118624 : Forces 13 101 11 [1,0,4,0,0,7,6,8,9,10,2,3] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step64369 : Forces 13 101 10 [1,0,4,0,0,7,6,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118621⟩, True.intro⟩, step118622⟩, step118623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64370 : Forces 13 101 10 [1,0,4,0,0,7,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30397 : Forces 13 101 9 [1,0,4,0,0,7,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64366⟩, True.intro⟩, step64367⟩, step64368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64369⟩, step64370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64371 : Forces 13 101 10 [1,0,4,0,0,7,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64372 : Forces 13 101 10 [1,9,4,0,0,7,6,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64373 : Forces 13 101 10 [1,0,4,9,0,7,6,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step118625 : Forces 13 101 11 [1,0,4,0,9,7,6,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276324 : Forces 13 101 13 [1,10,4,0,9,7,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276325 : Forces 13 101 13 [1,10,4,12,9,7,6,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step449496 : Forces 13 101 18 [1,10,4,0,9,7,6,12,8,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449497 : Forces 13 101 18 [1,10,4,17,9,7,6,12,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step449498 : Forces 13 101 18 [1,10,4,0,9,7,6,12,8,17,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step445498 : Forces 13 101 17 [1,10,4,0,9,7,6,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step449496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434927 : Forces 13 101 16 [1,10,4,0,9,7,6,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step445498
  decide +kernel

theorem step410296 : Forces 13 101 15 [1,10,4,0,9,7,6,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434927
  decide +kernel

theorem step361593 : Forces 13 101 14 [1,10,4,0,9,7,6,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410296
  decide +kernel

theorem step276326 : Forces 13 101 13 [1,10,4,0,9,7,6,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step361593
  decide +kernel

theorem step276327 : Forces 13 101 13 [1,10,4,0,9,7,6,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step188799 : Forces 13 101 12 [1,10,4,0,9,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276326⟩, True.intro⟩, step276327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118626 : Forces 13 101 11 [1,10,4,0,9,7,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188799
  decide +kernel

theorem step118627 : Forces 13 101 11 [1,0,4,10,9,7,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118628 : Forces 13 101 11 [1,0,4,0,9,7,6,10,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118629 : Forces 13 101 11 [1,0,4,0,9,7,6,0,8,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x13210710830d14830e1882),(208,p 0x13210710830910830e1882),(625,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step64374 : Forces 13 101 10 [1,0,4,0,9,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118626⟩, True.intro⟩, step118627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118628⟩, True.intro⟩, step118629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118630 : Forces 13 101 11 [1,0,4,0,0,7,6,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118631 : Forces 13 101 11 [1,10,4,0,0,7,6,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118632 : Forces 13 101 11 [1,0,4,10,0,7,6,9,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118633 : Forces 13 101 11 [1,0,4,0,10,7,6,9,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118634 : Forces 13 101 11 [1,0,4,0,0,7,6,9,8,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64375 : Forces 13 101 10 [1,0,4,0,0,7,6,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118631⟩, True.intro⟩, step118632⟩, step118633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64376 : Forces 13 101 10 [1,0,4,0,0,7,6,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step30398 : Forces 13 101 9 [1,0,4,0,0,7,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64372⟩, True.intro⟩, step64373⟩, step64374⟩, True.intro⟩, True.intro⟩, step64375⟩, True.intro⟩, step64376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30399 : Forces 13 101 9 [1,0,4,0,0,7,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step13969 : Forces 13 101 8 [1,0,4,0,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30394⟩, True.intro⟩, step30395⟩, step30396⟩, True.intro⟩, True.intro⟩, step30397⟩, step30398⟩, step30399⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
