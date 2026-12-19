import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30400 : Forces 13 101 9 [1,0,4,0,0,0,6,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step30401 : Forces 13 101 9 [1,8,4,0,0,0,6,7,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step64377 : Forces 13 101 10 [1,0,4,8,0,0,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64378 : Forces 13 101 10 [1,9,4,8,0,0,6,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64379 : Forces 13 101 10 [1,0,4,8,9,0,6,7,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118635 : Forces 13 101 11 [1,0,4,8,0,9,6,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118636 : Forces 13 101 11 [1,10,4,8,0,9,6,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step118637 : Forces 13 101 11 [1,0,4,8,10,9,6,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step118638 : Forces 13 101 11 [1,0,4,8,0,9,6,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118639 : Forces 13 101 11 [1,0,4,8,0,9,6,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64380 : Forces 13 101 10 [1,0,4,8,0,9,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118636⟩, True.intro⟩, True.intro⟩, step118637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118638⟩, step118639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64381 : Forces 13 101 10 [1,0,4,8,0,0,6,7,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c9a239481ca3162882),(3,p 0x64b52489a294814a3122082),(1,p 0xc52889a294814a3122082),(2,p 0x318c)] ?_
  decide +kernel

theorem step64382 : Forces 13 101 10 [1,0,4,8,0,0,6,7,0,9,2,3] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c9a239481ca3162882),(333,p 0x4c94a089a294814a3122082),(667,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step30402 : Forces 13 101 9 [1,0,4,8,0,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64378⟩, True.intro⟩, True.intro⟩, step64379⟩, step64380⟩, True.intro⟩, True.intro⟩, step64381⟩, step64382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64383 : Forces 13 101 10 [1,0,4,0,8,0,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step64384 : Forces 13 101 10 [1,9,4,0,8,0,6,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64385 : Forces 13 101 10 [1,0,4,9,8,0,6,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64386 : Forces 13 101 10 [1,0,4,0,8,9,6,7,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step118640 : Forces 13 101 11 [1,0,4,0,8,0,6,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step276328 : Forces 13 101 13 [1,10,4,0,8,0,6,7,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276329 : Forces 13 101 13 [1,10,4,12,8,0,6,7,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step449499 : Forces 13 101 18 [1,10,4,0,8,12,6,7,9,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449500 : Forces 13 101 18 [1,10,4,17,8,12,6,7,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step449501 : Forces 13 101 18 [1,10,4,0,8,12,6,7,9,17,2,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step445499 : Forces 13 101 17 [1,10,4,0,8,12,6,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step449499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434928 : Forces 13 101 16 [1,10,4,0,8,12,6,7,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445499
  decide +kernel

theorem step410297 : Forces 13 101 15 [1,10,4,0,8,12,6,7,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434928
  decide +kernel

theorem step361594 : Forces 13 101 14 [1,10,4,0,8,12,6,7,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410297
  decide +kernel

theorem step276330 : Forces 13 101 13 [1,10,4,0,8,12,6,7,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step361594
  decide +kernel

theorem step276331 : Forces 13 101 13 [1,10,4,0,8,0,6,7,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step188800 : Forces 13 101 12 [1,10,4,0,8,0,6,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step276328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276329⟩, True.intro⟩, step276330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118641 : Forces 13 101 11 [1,10,4,0,8,0,6,7,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188800
  decide +kernel

theorem step118642 : Forces 13 101 11 [1,0,4,10,8,0,6,7,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step118643 : Forces 13 101 11 [1,0,4,0,8,10,6,7,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118644 : Forces 13 101 11 [1,0,4,0,8,0,6,7,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64387 : Forces 13 101 10 [1,0,4,0,8,0,6,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118641⟩, True.intro⟩, step118642⟩, True.intro⟩, step118643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118645 : Forces 13 101 11 [1,0,4,0,8,0,6,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step118646 : Forces 13 101 11 [1,10,4,0,8,0,6,7,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118647 : Forces 13 101 11 [1,0,4,10,8,0,6,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step118648 : Forces 13 101 11 [1,0,4,0,8,10,6,7,0,9,2,3] [] Required := by
  refine priced 10000 [(333,p 0x64c4a0624e2d261292911c83162882),(167,p 0x192d2812938b14830e1882),(1667,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step118649 : Forces 13 101 11 [1,0,4,0,8,0,6,7,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64388 : Forces 13 101 10 [1,0,4,0,8,0,6,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step118645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118646⟩, True.intro⟩, step118647⟩, True.intro⟩, step118648⟩, True.intro⟩, True.intro⟩, step118649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30403 : Forces 13 101 9 [1,0,4,0,8,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64384⟩, True.intro⟩, step64385⟩, True.intro⟩, step64386⟩, True.intro⟩, True.intro⟩, step64387⟩, step64388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64389 : Forces 13 101 10 [1,0,4,0,0,8,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64390 : Forces 13 101 10 [1,9,4,0,0,8,6,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64391 : Forces 13 101 10 [1,0,4,9,0,8,6,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64392 : Forces 13 101 10 [1,0,4,0,9,8,6,7,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step118650 : Forces 13 101 11 [1,0,4,0,0,8,6,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118651 : Forces 13 101 11 [1,10,4,0,0,8,6,7,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118652 : Forces 13 101 11 [1,0,4,10,0,8,6,7,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118653 : Forces 13 101 11 [1,0,4,0,10,8,6,7,9,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x326292314818a38f1c83162882),(1666,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step118654 : Forces 13 101 11 [1,0,4,0,0,8,6,7,9,10,2,3] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step64393 : Forces 13 101 10 [1,0,4,0,0,8,6,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118651⟩, True.intro⟩, step118652⟩, step118653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64394 : Forces 13 101 10 [1,0,4,0,0,8,6,7,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30404 : Forces 13 101 9 [1,0,4,0,0,8,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64390⟩, True.intro⟩, step64391⟩, step64392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64393⟩, step64394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64395 : Forces 13 101 10 [1,0,4,0,0,0,6,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64396 : Forces 13 101 10 [1,9,4,0,0,0,6,7,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64397 : Forces 13 101 10 [1,0,4,9,0,0,6,7,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step118655 : Forces 13 101 11 [1,0,4,0,9,0,6,7,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118656 : Forces 13 101 11 [1,10,4,0,9,0,6,7,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118657 : Forces 13 101 11 [1,0,4,10,9,0,6,7,8,0,2,3] [] Required := by
  refine priced 10002 [(179,p 0xc98a48c520628e4c931439881cc3162882),(714,p 0xc98a48c5205a8e4c8314398818c3162882),(714,p 0x18c60e1882)] ?_
  decide +kernel

theorem step118658 : Forces 13 101 11 [1,0,4,0,9,10,6,7,8,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x326292314818a38f1c83162882),(1666,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step118659 : Forces 13 101 11 [1,0,4,0,9,0,6,7,8,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64398 : Forces 13 101 10 [1,0,4,0,9,0,6,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step118655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118656⟩, True.intro⟩, step118657⟩, True.intro⟩, step118658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64399 : Forces 13 101 10 [1,0,4,0,0,9,6,7,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64400 : Forces 13 101 10 [1,0,4,0,0,0,6,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step30405 : Forces 13 101 9 [1,0,4,0,0,0,6,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step64395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64396⟩, True.intro⟩, step64397⟩, step64398⟩, step64399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30406 : Forces 13 101 9 [1,0,4,0,0,0,6,7,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step13970 : Forces 13 101 8 [1,0,4,0,0,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30401⟩, True.intro⟩, step30402⟩, step30403⟩, step30404⟩, True.intro⟩, True.intro⟩, step30405⟩, step30406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30407 : Forces 13 101 9 [1,0,4,0,0,0,6,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step118660 : Forces 13 101 11 [1,8,4,0,0,0,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step118661 : Forces 13 101 11 [1,8,4,10,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step188801 : Forces 13 101 12 [1,8,4,0,10,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188802 : Forces 13 101 12 [1,8,4,11,10,0,6,0,7,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step410298 : Forces 13 101 15 [1,8,4,0,10,11,6,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410299 : Forces 13 101 15 [1,8,4,14,10,11,6,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step410300 : Forces 13 101 15 [1,8,4,0,10,11,6,14,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410301 : Forces 13 101 15 [1,8,4,0,10,11,6,0,7,14,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step361595 : Forces 13 101 14 [1,8,4,0,10,11,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410300⟩, True.intro⟩, step410301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276332 : Forces 13 101 13 [1,8,4,0,10,11,6,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361595
  decide +kernel

theorem step188803 : Forces 13 101 12 [1,8,4,0,10,11,6,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276332
  decide +kernel

theorem step410302 : Forces 13 101 15 [1,8,4,0,10,0,6,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410303 : Forces 13 101 15 [1,8,4,14,10,0,6,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step410304 : Forces 13 101 15 [1,8,4,0,10,14,6,11,7,0,2,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step410305 : Forces 13 101 15 [1,8,4,0,10,0,6,11,7,14,2,3] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step361596 : Forces 13 101 14 [1,8,4,0,10,0,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410303⟩, True.intro⟩, step410304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276333 : Forces 13 101 13 [1,8,4,0,10,0,6,11,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361596
  decide +kernel

theorem step188804 : Forces 13 101 12 [1,8,4,0,10,0,6,11,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276333
  decide +kernel

theorem step188805 : Forces 13 101 12 [1,8,4,0,10,0,6,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118662 : Forces 13 101 11 [1,8,4,0,10,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188802⟩, True.intro⟩, step188803⟩, True.intro⟩, step188804⟩, True.intro⟩, step188805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188806 : Forces 13 101 12 [1,8,4,0,0,10,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188807 : Forces 13 101 12 [1,8,4,11,0,10,6,0,7,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step410306 : Forces 13 101 15 [1,8,4,0,11,10,6,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410307 : Forces 13 101 15 [1,8,4,14,11,10,6,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step410308 : Forces 13 101 15 [1,8,4,0,11,10,6,14,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410309 : Forces 13 101 15 [1,8,4,0,11,10,6,0,7,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361597 : Forces 13 101 14 [1,8,4,0,11,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410308⟩, True.intro⟩, step410309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276334 : Forces 13 101 13 [1,8,4,0,11,10,6,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361597
  decide +kernel

theorem step188808 : Forces 13 101 12 [1,8,4,0,11,10,6,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276334
  decide +kernel

theorem step188809 : Forces 13 101 12 [1,8,4,0,0,10,6,11,7,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5285922106),(1,p 0x294a)] ?_
  decide +kernel

theorem step188810 : Forces 13 101 12 [1,8,4,0,0,10,6,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118663 : Forces 13 101 11 [1,8,4,0,0,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188807⟩, step188808⟩, True.intro⟩, True.intro⟩, step188809⟩, True.intro⟩, step188810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188811 : Forces 13 101 12 [1,8,4,0,0,0,6,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step188812 : Forces 13 101 12 [1,8,4,11,0,0,6,10,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step410310 : Forces 13 101 15 [1,8,4,0,11,0,6,10,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410311 : Forces 13 101 15 [1,8,4,14,11,0,6,10,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x19314922398a)] ?_
  decide +kernel

theorem step434929 : Forces 13 101 16 [1,8,4,0,11,14,6,10,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434930 : Forces 13 101 16 [1,8,4,15,11,14,6,10,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step434931 : Forces 13 101 16 [1,8,4,0,11,14,6,10,7,15,2,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step410312 : Forces 13 101 15 [1,8,4,0,11,14,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step434929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410313 : Forces 13 101 15 [1,8,4,0,11,0,6,10,7,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step361598 : Forces 13 101 14 [1,8,4,0,11,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step410310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410311⟩, True.intro⟩, step410312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276335 : Forces 13 101 13 [1,8,4,0,11,0,6,10,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361598
  decide +kernel

theorem step188813 : Forces 13 101 12 [1,8,4,0,11,0,6,10,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276335
  decide +kernel

theorem step188814 : Forces 13 101 12 [1,8,4,0,0,11,6,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188815 : Forces 13 101 12 [1,8,4,0,0,0,6,10,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118664 : Forces 13 101 11 [1,8,4,0,0,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step188811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188812⟩, step188813⟩, step188814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118665 : Forces 13 101 11 [1,8,4,0,0,0,6,0,7,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64401 : Forces 13 101 10 [1,8,4,0,0,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118661⟩, step118662⟩, step118663⟩, True.intro⟩, step118664⟩, True.intro⟩, step118665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30408 : Forces 13 101 9 [1,8,4,0,0,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64401
  decide +kernel

theorem step30409 : Forces 13 101 9 [1,0,4,8,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(98,p 0x32629264b41c9a239481ca3162882),(98,p 0x32629264a41c9a239481ca3162882),(98,p 0x32629264a41c9a2394818a3162882),(294,p 0x3262924c941c99e314818a3122082),(294,p 0x3262924c941c89e314814a3122082),(687,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step64402 : Forces 13 101 10 [1,0,4,0,8,0,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188816 : Forces 13 101 12 [1,9,4,0,8,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188817 : Forces 13 101 12 [1,9,4,11,8,0,6,0,7,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step276336 : Forces 13 101 13 [1,9,4,0,8,11,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276337 : Forces 13 101 13 [1,9,4,12,8,11,6,0,7,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step276338 : Forces 13 101 13 [1,9,4,0,8,11,6,12,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step276339 : Forces 13 101 13 [1,9,4,0,8,11,6,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step188818 : Forces 13 101 12 [1,9,4,0,8,11,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step276336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276338⟩, True.intro⟩, step276339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276340 : Forces 13 101 13 [1,9,4,0,8,0,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276341 : Forces 13 101 13 [1,9,4,12,8,0,6,11,7,0,2,3] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step276342 : Forces 13 101 13 [1,9,4,0,8,12,6,11,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step276343 : Forces 13 101 13 [1,9,4,0,8,0,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step188819 : Forces 13 101 12 [1,9,4,0,8,0,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step276340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276341⟩, True.intro⟩, step276342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188820 : Forces 13 101 12 [1,9,4,0,8,0,6,0,7,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118666 : Forces 13 101 11 [1,9,4,0,8,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188817⟩, True.intro⟩, step188818⟩, True.intro⟩, step188819⟩, True.intro⟩, step188820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64403 : Forces 13 101 10 [1,9,4,0,8,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118666
  decide +kernel

theorem step64404 : Forces 13 101 10 [1,0,4,9,8,0,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118667 : Forces 13 101 11 [1,0,4,0,8,9,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118668 : Forces 13 101 11 [1,10,4,0,8,9,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118669 : Forces 13 101 11 [1,0,4,10,8,9,6,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118670 : Forces 13 101 11 [1,0,4,0,8,9,6,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118671 : Forces 13 101 11 [1,0,4,0,8,9,6,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64405 : Forces 13 101 10 [1,0,4,0,8,9,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118668⟩, True.intro⟩, step118669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118670⟩, True.intro⟩, step118671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118672 : Forces 13 101 11 [1,0,4,0,8,0,6,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118673 : Forces 13 101 11 [1,10,4,0,8,0,6,9,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118674 : Forces 13 101 11 [1,0,4,10,8,0,6,9,7,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step118675 : Forces 13 101 11 [1,0,4,0,8,10,6,9,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118676 : Forces 13 101 11 [1,0,4,0,8,0,6,9,7,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64406 : Forces 13 101 10 [1,0,4,0,8,0,6,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118673⟩, True.intro⟩, step118674⟩, True.intro⟩, step118675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64407 : Forces 13 101 10 [1,0,4,0,8,0,6,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30410 : Forces 13 101 9 [1,0,4,0,8,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64403⟩, True.intro⟩, step64404⟩, True.intro⟩, step64405⟩, True.intro⟩, step64406⟩, True.intro⟩, step64407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64408 : Forces 13 101 10 [1,0,4,0,0,8,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64409 : Forces 13 101 10 [1,9,4,0,0,8,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step64410 : Forces 13 101 10 [1,0,4,9,0,8,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step118677 : Forces 13 101 11 [1,0,4,0,9,8,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118678 : Forces 13 101 11 [1,10,4,0,9,8,6,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118679 : Forces 13 101 11 [1,0,4,10,9,8,6,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118680 : Forces 13 101 11 [1,0,4,0,9,8,6,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step118681 : Forces 13 101 11 [1,0,4,0,9,8,6,0,7,10,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step64411 : Forces 13 101 10 [1,0,4,0,9,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118678⟩, True.intro⟩, step118679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118680⟩, True.intro⟩, step118681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118682 : Forces 13 101 11 [1,0,4,0,0,8,6,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118683 : Forces 13 101 11 [1,10,4,0,0,8,6,9,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118684 : Forces 13 101 11 [1,0,4,10,0,8,6,9,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step188821 : Forces 13 101 12 [1,0,4,0,10,8,6,9,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188822 : Forces 13 101 12 [1,11,4,0,10,8,6,9,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step188823 : Forces 13 101 12 [1,0,4,11,10,8,6,9,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step188824 : Forces 13 101 12 [1,0,4,0,10,8,6,9,7,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118685 : Forces 13 101 11 [1,0,4,0,10,8,6,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step188821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188822⟩, True.intro⟩, step188823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118686 : Forces 13 101 11 [1,0,4,0,0,8,6,9,7,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64412 : Forces 13 101 10 [1,0,4,0,0,8,6,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118683⟩, True.intro⟩, step118684⟩, step118685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64413 : Forces 13 101 10 [1,0,4,0,0,8,6,0,7,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30411 : Forces 13 101 9 [1,0,4,0,0,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64409⟩, True.intro⟩, step64410⟩, step64411⟩, True.intro⟩, True.intro⟩, step64412⟩, True.intro⟩, step64413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64414 : Forces 13 101 10 [1,0,4,0,0,0,6,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64415 : Forces 13 101 10 [1,9,4,0,0,0,6,8,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step64416 : Forces 13 101 10 [1,0,4,9,0,0,6,8,7,0,2,3] [] Required := by
  refine priced 10000 [(682,p 0x19314918a40b51c9a2394818a3162882),(227,p 0x64c52499e294814a3122082),(227,p 0x64b52489a294814a3122082),(455,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step118687 : Forces 13 101 11 [1,0,4,0,9,0,6,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118688 : Forces 13 101 11 [1,10,4,0,9,0,6,8,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118689 : Forces 13 101 11 [1,0,4,10,9,0,6,8,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118690 : Forces 13 101 11 [1,0,4,0,9,10,6,8,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118691 : Forces 13 101 11 [1,0,4,0,9,0,6,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64417 : Forces 13 101 10 [1,0,4,0,9,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step118687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118688⟩, True.intro⟩, step118689⟩, True.intro⟩, step118690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64418 : Forces 13 101 10 [1,0,4,0,0,9,6,8,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64419 : Forces 13 101 10 [1,0,4,0,0,0,6,8,7,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30412 : Forces 13 101 9 [1,0,4,0,0,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step64414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64415⟩, True.intro⟩, step64416⟩, step64417⟩, step64418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30413 : Forces 13 101 9 [1,0,4,0,0,0,6,0,7,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step13971 : Forces 13 101 8 [1,0,4,0,0,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30408⟩, True.intro⟩, step30409⟩, step30410⟩, step30411⟩, True.intro⟩, step30412⟩, True.intro⟩, step30413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30414 : Forces 13 101 9 [1,0,4,0,0,0,6,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step30415 : Forces 13 101 9 [1,8,4,0,0,0,6,0,0,7,2,3] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step30416 : Forces 13 101 9 [1,0,4,8,0,0,6,0,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step118692 : Forces 13 101 11 [1,0,4,0,8,0,6,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step118693 : Forces 13 101 11 [1,10,4,0,8,0,6,0,0,7,2,3] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step118694 : Forces 13 101 11 [1,0,4,10,8,0,6,0,0,7,2,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2620e44831439881cc3162882),(409,p 0xcb2520e44831439881cc3162882),(182,p 0xcb2520e448314398818c3162882),(272,p 0x32990838f18c5122082),(546,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step118695 : Forces 13 101 11 [1,0,4,0,8,10,6,0,0,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step188825 : Forces 13 101 12 [1,0,4,0,8,0,6,10,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188826 : Forces 13 101 12 [1,11,4,0,8,0,6,10,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188827 : Forces 13 101 12 [1,0,4,11,8,0,6,10,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step188828 : Forces 13 101 12 [1,0,4,0,8,11,6,10,0,7,2,3] [] Required := by
  refine priced 20 [(1,p 0x326250312712930f1c83162882),(1,p 0xc92940b14830e1882),(2,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step188829 : Forces 13 101 12 [1,0,4,0,8,0,6,10,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118696 : Forces 13 101 11 [1,0,4,0,8,0,6,10,0,7,2,3] [] Required := by
  refine splitGap ?_ step188825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188826⟩, True.intro⟩, step188827⟩, True.intro⟩, step188828⟩, True.intro⟩, True.intro⟩, step188829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118697 : Forces 13 101 11 [1,0,4,0,8,0,6,0,10,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step64420 : Forces 13 101 10 [1,0,4,0,8,0,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step118692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118693⟩, True.intro⟩, step118694⟩, True.intro⟩, step118695⟩, True.intro⟩, step118696⟩, step118697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30417 : Forces 13 101 9 [1,0,4,0,8,0,6,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64420
  decide +kernel

theorem step118698 : Forces 13 101 11 [1,0,4,0,0,8,6,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step118699 : Forces 13 101 11 [1,10,4,0,0,8,6,0,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118700 : Forces 13 101 11 [1,0,4,10,0,8,6,0,0,7,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118701 : Forces 13 101 11 [1,0,4,0,10,8,6,0,0,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step118702 : Forces 13 101 11 [1,0,4,0,0,8,6,10,0,7,2,3] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c524c44f1c83162882),(2,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step118703 : Forces 13 101 11 [1,0,4,0,0,8,6,0,10,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step64421 : Forces 13 101 10 [1,0,4,0,0,8,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step118698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118699⟩, True.intro⟩, step118700⟩, step118701⟩, True.intro⟩, True.intro⟩, step118702⟩, step118703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30418 : Forces 13 101 9 [1,0,4,0,0,8,6,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64421
  decide +kernel

theorem step30419 : Forces 13 101 9 [1,0,4,0,0,0,6,8,0,7,2,3] [] Required := by
  refine priced 10002 [(227,p 0x19312818939344f1c83162882),(455,p 0x19312818939344f1883162882),(682,p 0x12948f34910830e1882),(454,p 0x12948f2c910830e1882),(455,p 0x294a)] ?_
  decide +kernel

theorem step30420 : Forces 13 101 9 [1,0,4,0,0,0,6,0,8,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13972 : Forces 13 101 8 [1,0,4,0,0,0,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30415⟩, True.intro⟩, step30416⟩, step30417⟩, step30418⟩, True.intro⟩, step30419⟩, step30420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13973 : Forces 13 101 8 [1,0,4,0,0,0,0,6,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step13974 : Forces 13 101 8 [1,7,4,0,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a089a6922106),(3334,p 0x25291e6962108)] ?_
  decide +kernel

end Pure13L101
