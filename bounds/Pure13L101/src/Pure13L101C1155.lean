import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35910 : Forces 13 101 9 [1,6,5,0,3,0,4,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step35911 : Forces 13 101 9 [1,6,5,8,3,0,4,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step35912 : Forces 13 101 9 [1,6,5,0,3,8,4,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step35913 : Forces 13 101 9 [1,6,5,0,3,0,4,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step76228 : Forces 13 101 10 [1,6,5,0,3,0,4,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76229 : Forces 13 101 10 [1,6,5,9,3,0,4,0,8,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76230 : Forces 13 101 10 [1,6,5,0,3,9,4,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step76231 : Forces 13 101 10 [1,6,5,0,3,0,4,9,8,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step136344 : Forces 13 101 11 [1,6,5,0,3,0,4,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136345 : Forces 13 101 11 [1,6,5,10,3,0,4,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step136346 : Forces 13 101 11 [1,6,5,0,3,10,4,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step136347 : Forces 13 101 11 [1,6,5,0,3,0,4,10,8,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136348 : Forces 13 101 11 [1,6,5,0,3,0,4,0,8,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76232 : Forces 13 101 10 [1,6,5,0,3,0,4,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step136344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136345⟩, True.intro⟩, step136346⟩, True.intro⟩, step136347⟩, True.intro⟩, True.intro⟩, step136348⟩, True.intro⟩
  decide +kernel

theorem step76233 : Forces 13 101 10 [1,6,5,0,3,0,4,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35914 : Forces 13 101 9 [1,6,5,0,3,0,4,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step76228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76229⟩, True.intro⟩, step76230⟩, True.intro⟩, step76231⟩, True.intro⟩, step76232⟩, step76233⟩, True.intro⟩
  decide +kernel

theorem step76234 : Forces 13 101 10 [1,6,5,0,3,0,4,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76235 : Forces 13 101 10 [1,6,5,9,3,0,4,0,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76236 : Forces 13 101 10 [1,6,5,0,3,9,4,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step136349 : Forces 13 101 11 [1,6,5,0,3,0,4,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136350 : Forces 13 101 11 [1,6,5,10,3,0,4,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step136351 : Forces 13 101 11 [1,6,5,0,3,10,4,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step136352 : Forces 13 101 11 [1,6,5,0,3,0,4,9,10,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136353 : Forces 13 101 11 [1,6,5,0,3,0,4,9,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76237 : Forces 13 101 10 [1,6,5,0,3,0,4,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step136349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136350⟩, True.intro⟩, step136351⟩, True.intro⟩, True.intro⟩, step136352⟩, True.intro⟩, step136353⟩, True.intro⟩
  decide +kernel

theorem step136354 : Forces 13 101 11 [1,6,5,0,3,0,4,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136355 : Forces 13 101 11 [1,6,5,10,3,0,4,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step136356 : Forces 13 101 11 [1,6,5,0,3,10,4,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step136357 : Forces 13 101 11 [1,6,5,0,3,0,4,10,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136358 : Forces 13 101 11 [1,6,5,0,3,0,4,0,9,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step76238 : Forces 13 101 10 [1,6,5,0,3,0,4,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step136354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136355⟩, True.intro⟩, step136356⟩, True.intro⟩, step136357⟩, True.intro⟩, True.intro⟩, step136358⟩, True.intro⟩
  decide +kernel

theorem step76239 : Forces 13 101 10 [1,6,5,0,3,0,4,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35915 : Forces 13 101 9 [1,6,5,0,3,0,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step76234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76235⟩, True.intro⟩, step76236⟩, True.intro⟩, step76237⟩, step76238⟩, True.intro⟩, step76239⟩, True.intro⟩
  decide +kernel

theorem step76240 : Forces 13 101 10 [1,6,5,0,3,0,4,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step76241 : Forces 13 101 10 [1,6,5,9,3,0,4,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76242 : Forces 13 101 10 [1,6,5,0,3,9,4,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step76243 : Forces 13 101 10 [1,6,5,0,3,0,4,9,0,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x195494a04a4e44831458a41852082102),(476,p 0x1525291e318a),(3809,p 0x2a4a52)] ?_
  decide +kernel

theorem step378727 : Forces 13 101 14 [1,6,5,0,3,0,4,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step378728 : Forces 13 101 14 [1,6,5,13,3,0,4,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step419286 : Forces 13 101 15 [1,6,5,0,3,13,4,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419287 : Forces 13 101 15 [1,6,5,14,3,13,4,0,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step438937 : Forces 13 101 16 [1,6,5,0,3,13,4,14,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438938 : Forces 13 101 16 [1,6,5,15,3,13,4,14,9,0,8,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step438939 : Forces 13 101 16 [1,6,5,0,3,13,4,14,9,15,8,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step419288 : Forces 13 101 15 [1,6,5,0,3,13,4,14,9,0,8,2] [] Required := by
  refine splitGap ?_ step438937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438940 : Forces 13 101 16 [1,6,5,0,3,13,4,0,9,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438941 : Forces 13 101 16 [1,6,5,15,3,13,4,0,9,14,8,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step438942 : Forces 13 101 16 [1,6,5,0,3,13,4,15,9,14,8,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step419289 : Forces 13 101 15 [1,6,5,0,3,13,4,0,9,14,8,2] [] Required := by
  refine splitGap ?_ step438940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378729 : Forces 13 101 14 [1,6,5,0,3,13,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step419286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419288⟩, True.intro⟩, step419289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419290 : Forces 13 101 15 [1,6,5,0,3,0,4,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419291 : Forces 13 101 15 [1,6,5,14,3,0,4,13,9,0,8,2] [] Required := by
  refine collision 2 5 7 9 22 ?_
  decide +kernel

theorem step419292 : Forces 13 101 15 [1,6,5,0,3,14,4,13,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step419293 : Forces 13 101 15 [1,6,5,0,3,0,4,13,9,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step378730 : Forces 13 101 14 [1,6,5,0,3,0,4,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step419290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419291⟩, True.intro⟩, step419292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419294 : Forces 13 101 15 [1,6,5,0,3,0,4,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419295 : Forces 13 101 15 [1,6,5,14,3,0,4,0,9,13,8,2] [] Required := by
  refine collision 2 5 8 10 22 ?_
  decide +kernel

theorem step419296 : Forces 13 101 15 [1,6,5,0,3,14,4,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step419297 : Forces 13 101 15 [1,6,5,0,3,0,4,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step378731 : Forces 13 101 14 [1,6,5,0,3,0,4,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step419294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419295⟩, True.intro⟩, step419296⟩, True.intro⟩, step419297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305917 : Forces 13 101 13 [1,6,5,0,3,0,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step378727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378728⟩, True.intro⟩, step378729⟩, True.intro⟩, step378730⟩, True.intro⟩, step378731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213163 : Forces 13 101 12 [1,6,5,0,3,0,4,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step305917
  decide +kernel

theorem step136359 : Forces 13 101 11 [1,6,5,0,3,0,4,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step213163
  decide +kernel

theorem step76244 : Forces 13 101 10 [1,6,5,0,3,0,4,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136359
  decide +kernel

theorem step378732 : Forces 13 101 14 [1,6,5,0,3,0,4,0,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step378733 : Forces 13 101 14 [1,6,5,13,3,0,4,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step378734 : Forces 13 101 14 [1,6,5,0,3,13,4,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378735 : Forces 13 101 14 [1,6,5,0,3,0,4,13,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step419298 : Forces 13 101 15 [1,6,5,0,3,0,4,0,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419299 : Forces 13 101 15 [1,6,5,14,3,0,4,0,13,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step419300 : Forces 13 101 15 [1,6,5,0,3,14,4,0,13,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step438943 : Forces 13 101 16 [1,6,5,0,3,0,4,14,13,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438944 : Forces 13 101 16 [1,6,5,15,3,0,4,14,13,9,8,2] [] Required := by
  refine collision 0 5 8 11 30 ?_
  decide +kernel

theorem step438945 : Forces 13 101 16 [1,6,5,0,3,15,4,14,13,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step419301 : Forces 13 101 15 [1,6,5,0,3,0,4,14,13,9,8,2] [] Required := by
  refine splitGap ?_ step438943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438944⟩, True.intro⟩, step438945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378736 : Forces 13 101 14 [1,6,5,0,3,0,4,0,13,9,8,2] [] Required := by
  refine splitGap ?_ step419298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419299⟩, True.intro⟩, step419300⟩, True.intro⟩, step419301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305918 : Forces 13 101 13 [1,6,5,0,3,0,4,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step378732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378733⟩, True.intro⟩, step378734⟩, True.intro⟩, step378735⟩, step378736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213164 : Forces 13 101 12 [1,6,5,0,3,0,4,0,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step305918
  decide +kernel

theorem step136360 : Forces 13 101 11 [1,6,5,0,3,0,4,0,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step213164
  decide +kernel

theorem step76245 : Forces 13 101 10 [1,6,5,0,3,0,4,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136360
  decide +kernel

theorem step35916 : Forces 13 101 9 [1,6,5,0,3,0,4,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step76240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76241⟩, True.intro⟩, step76242⟩, True.intro⟩, step76243⟩, step76244⟩, step76245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16026 : Forces 13 101 8 [1,6,5,0,3,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35911⟩, True.intro⟩, step35912⟩, True.intro⟩, step35913⟩, step35914⟩, step35915⟩, step35916⟩, True.intro⟩
  decide +kernel

theorem step7369 : Forces 13 101 7 [1,6,5,0,3,0,4,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16026
  decide +kernel

theorem step7370 : Forces 13 101 7 [1,0,5,6,3,0,4,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step7371 : Forces 13 101 7 [1,0,5,0,3,6,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step16027 : Forces 13 101 8 [1,0,5,0,3,0,4,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step16028 : Forces 13 101 8 [1,7,5,0,3,0,4,6,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65964a4a0524e44831468a41852082902),(357,p 0x65954a4a04a4e44831458a41852082902),(179,p 0x19655252812939120c5162906),(1786,p 0x195494a4318c)] ?_
  decide +kernel

theorem step16029 : Forces 13 101 8 [1,0,5,7,3,0,4,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step16030 : Forces 13 101 8 [1,0,5,0,3,7,4,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step16031 : Forces 13 101 8 [1,0,5,0,3,0,4,6,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step35917 : Forces 13 101 9 [1,0,5,0,3,0,4,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35918 : Forces 13 101 9 [1,8,5,0,3,0,4,6,0,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step35919 : Forces 13 101 9 [1,0,5,8,3,0,4,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step35920 : Forces 13 101 9 [1,0,5,0,3,8,4,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35921 : Forces 13 101 9 [1,0,5,0,3,0,4,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step35922 : Forces 13 101 9 [1,0,5,0,3,0,4,6,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16032 : Forces 13 101 8 [1,0,5,0,3,0,4,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step35917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35918⟩, True.intro⟩, step35919⟩, True.intro⟩, step35920⟩, True.intro⟩, True.intro⟩, step35921⟩, True.intro⟩, step35922⟩, True.intro⟩
  decide +kernel

theorem step35923 : Forces 13 101 9 [1,0,5,0,3,0,4,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step35924 : Forces 13 101 9 [1,8,5,0,3,0,4,6,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35925 : Forces 13 101 9 [1,0,5,8,3,0,4,6,0,0,7,2] [] Required := by
  refine priced 21 [(1,p 0x1964c4a05a4e44831441881cc3162882),(1,p 0x1964c4a0524e448314418818c3162882)] ?_
  decide +kernel

theorem step35926 : Forces 13 101 9 [1,0,5,0,3,8,4,6,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step35927 : Forces 13 101 9 [1,0,5,0,3,0,4,6,8,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step213165 : Forces 13 101 12 [1,0,5,0,3,0,4,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213166 : Forces 13 101 12 [1,11,5,0,3,0,4,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213167 : Forces 13 101 12 [1,0,5,11,3,0,4,6,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c8314418820c3162882),(1,p 0x992940f18c50e1882),(1,p 0x25290e1882)] ?_
  decide +kernel

theorem step213168 : Forces 13 101 12 [1,0,5,0,3,11,4,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step213169 : Forces 13 101 12 [1,0,5,0,3,0,4,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step136361 : Forces 13 101 11 [1,0,5,0,3,0,4,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step213165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213166⟩, True.intro⟩, step213167⟩, True.intro⟩, step213168⟩, True.intro⟩, True.intro⟩, step213169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76246 : Forces 13 101 10 [1,0,5,0,3,0,4,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step136361
  decide +kernel

theorem step35928 : Forces 13 101 9 [1,0,5,0,3,0,4,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step76246
  decide +kernel

theorem step16033 : Forces 13 101 8 [1,0,5,0,3,0,4,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step35923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35924⟩, True.intro⟩, step35925⟩, True.intro⟩, step35926⟩, True.intro⟩, True.intro⟩, step35927⟩, step35928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7372 : Forces 13 101 7 [1,0,5,0,3,0,4,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step16027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16028⟩, True.intro⟩, step16029⟩, True.intro⟩, step16030⟩, True.intro⟩, True.intro⟩, step16031⟩, step16032⟩, step16033⟩, True.intro⟩
  decide +kernel

theorem step16034 : Forces 13 101 8 [1,0,5,0,3,0,4,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step76247 : Forces 13 101 10 [1,7,5,0,3,0,4,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76248 : Forces 13 101 10 [1,7,5,9,3,0,4,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76249 : Forces 13 101 10 [1,7,5,0,3,9,4,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step76250 : Forces 13 101 10 [1,7,5,0,3,0,4,9,6,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step136362 : Forces 13 101 11 [1,7,5,0,3,0,4,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136363 : Forces 13 101 11 [1,7,5,10,3,0,4,0,6,9,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step136364 : Forces 13 101 11 [1,7,5,0,3,10,4,0,6,9,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136365 : Forces 13 101 11 [1,7,5,0,3,0,4,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136366 : Forces 13 101 11 [1,7,5,0,3,0,4,0,6,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76251 : Forces 13 101 10 [1,7,5,0,3,0,4,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step136362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136363⟩, True.intro⟩, step136364⟩, True.intro⟩, step136365⟩, True.intro⟩, True.intro⟩, step136366⟩, True.intro⟩
  decide +kernel

theorem step136367 : Forces 13 101 11 [1,7,5,0,3,0,4,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136368 : Forces 13 101 11 [1,7,5,10,3,0,4,0,6,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136369 : Forces 13 101 11 [1,7,5,0,3,10,4,0,6,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136370 : Forces 13 101 11 [1,7,5,0,3,0,4,10,6,0,9,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step136371 : Forces 13 101 11 [1,7,5,0,3,0,4,0,6,10,9,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step76252 : Forces 13 101 10 [1,7,5,0,3,0,4,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step136367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136368⟩, True.intro⟩, step136369⟩, True.intro⟩, step136370⟩, True.intro⟩, step136371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35929 : Forces 13 101 9 [1,7,5,0,3,0,4,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step76247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76248⟩, True.intro⟩, step76249⟩, True.intro⟩, step76250⟩, True.intro⟩, step76251⟩, step76252⟩, True.intro⟩
  decide +kernel

theorem step16035 : Forces 13 101 8 [1,7,5,0,3,0,4,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step35929
  decide +kernel

theorem step16036 : Forces 13 101 8 [1,0,5,7,3,0,4,0,6,0,0,2] [] Required := by
  refine priced 40 [(1,p 0x32c98a499310726498a1cc4162882),(2,p 0x32c98a495250722418a1cc4162882),(1,p 0x1964c524992839120c5161882),(1,p 0x1964a524992838f1cc50e1882),(1,p 0x1964a524890838f1cc50e1882),(1,p 0x316b0a1082),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step16037 : Forces 13 101 8 [1,0,5,0,3,7,4,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16038 : Forces 13 101 8 [1,0,5,0,3,0,4,7,6,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16039 : Forces 13 101 8 [1,0,5,0,3,0,4,0,6,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35930 : Forces 13 101 9 [1,0,5,0,3,0,4,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step35931 : Forces 13 101 9 [1,8,5,0,3,0,4,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35932 : Forces 13 101 9 [1,0,5,8,3,0,4,0,6,0,7,2] [] Required := by
  refine priced 10004 [(385,p 0x19314932620e4c831441881cc3162882),(192,p 0xc98a495250722398a1cc4162882),(577,p 0xc98a495250722398a1cc4122082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step35933 : Forces 13 101 9 [1,0,5,0,3,8,4,0,6,0,7,2] [] Required := by
  refine priced 10004 [(417,p 0x19314932620e29061482911c831e3882),(583,p 0xc98a493250710830d14830e1882),(667,p 0x294a0e1882)] ?_
  decide +kernel

theorem step35934 : Forces 13 101 9 [1,0,5,0,3,0,4,8,6,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step35935 : Forces 13 101 9 [1,0,5,0,3,0,4,0,6,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step16040 : Forces 13 101 8 [1,0,5,0,3,0,4,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step35930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35931⟩, True.intro⟩, step35932⟩, True.intro⟩, step35933⟩, True.intro⟩, step35934⟩, True.intro⟩, step35935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7373 : Forces 13 101 7 [1,0,5,0,3,0,4,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step16034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16035⟩, True.intro⟩, step16036⟩, True.intro⟩, step16037⟩, True.intro⟩, step16038⟩, True.intro⟩, step16039⟩, step16040⟩, True.intro⟩
  decide +kernel

theorem step16041 : Forces 13 101 8 [1,0,5,0,3,0,4,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76253 : Forces 13 101 10 [1,7,5,0,3,0,4,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76254 : Forces 13 101 10 [1,7,5,9,3,0,4,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76255 : Forces 13 101 10 [1,7,5,0,3,9,4,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step76256 : Forces 13 101 10 [1,7,5,0,3,0,4,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step136372 : Forces 13 101 11 [1,7,5,0,3,0,4,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136373 : Forces 13 101 11 [1,7,5,10,3,0,4,0,9,6,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step136374 : Forces 13 101 11 [1,7,5,0,3,10,4,0,9,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136375 : Forces 13 101 11 [1,7,5,0,3,0,4,10,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136376 : Forces 13 101 11 [1,7,5,0,3,0,4,0,9,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76257 : Forces 13 101 10 [1,7,5,0,3,0,4,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step136372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136373⟩, True.intro⟩, step136374⟩, True.intro⟩, step136375⟩, True.intro⟩, True.intro⟩, step136376⟩, True.intro⟩
  decide +kernel

theorem step136377 : Forces 13 101 11 [1,7,5,0,3,0,4,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step136378 : Forces 13 101 11 [1,7,5,10,3,0,4,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step136379 : Forces 13 101 11 [1,7,5,0,3,10,4,0,0,6,9,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step446908 : Forces 13 101 17 [1,7,5,0,3,0,4,10,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446909 : Forces 13 101 17 [1,7,5,16,3,0,4,10,0,6,9,2] [] Required := by
  refine priced 10000 [(10,p 0xc98940c49c99262873103986),(98,p 0xc94940949c89062873103986),(188,p 0x64a4a04a4e4483143188),(532,p 0x325250252722418a),(99,p 0x2e4a50252722418a),(621,p 0x2e4a50252722398a),(99,p 0x17252822398a),(20,p 0x25291e398a),(118,p 0x94a4318c)] ?_
  decide +kernel

theorem step446910 : Forces 13 101 17 [1,7,5,0,3,16,4,10,0,6,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step446911 : Forces 13 101 17 [1,7,5,0,3,0,4,10,16,6,9,2] [] Required := by
  refine priced 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step438946 : Forces 13 101 16 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step446908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446909⟩, True.intro⟩, step446910⟩, True.intro⟩, True.intro⟩, step446911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419302 : Forces 13 101 15 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step438946
  decide +kernel

theorem step378737 : Forces 13 101 14 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step419302
  decide +kernel

theorem step305919 : Forces 13 101 13 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine advance 0 3 ?_ step378737
  decide +kernel

theorem step213170 : Forces 13 101 12 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine advance 1 3 ?_ step305919
  decide +kernel

theorem step136380 : Forces 13 101 11 [1,7,5,0,3,0,4,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step213170
  decide +kernel

theorem step136381 : Forces 13 101 11 [1,7,5,0,3,0,4,0,10,6,9,2] [] Required := by
  refine priced 8 [(2,p 0x990838f1cc5162906),(1,p 0x22420e)] ?_
  decide +kernel

theorem step76258 : Forces 13 101 10 [1,7,5,0,3,0,4,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step136377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136378⟩, True.intro⟩, step136379⟩, True.intro⟩, step136380⟩, step136381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35936 : Forces 13 101 9 [1,7,5,0,3,0,4,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step76253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76254⟩, True.intro⟩, step76255⟩, True.intro⟩, step76256⟩, step76257⟩, True.intro⟩, step76258⟩, True.intro⟩
  decide +kernel

theorem step16042 : Forces 13 101 8 [1,7,5,0,3,0,4,0,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step35936
  decide +kernel

theorem step16043 : Forces 13 101 8 [1,0,5,7,3,0,4,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step16044 : Forces 13 101 8 [1,0,5,0,3,7,4,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step35937 : Forces 13 101 9 [1,0,5,0,3,0,4,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step136382 : Forces 13 101 11 [1,8,5,0,3,0,4,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136383 : Forces 13 101 11 [1,8,5,10,3,0,4,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136384 : Forces 13 101 11 [1,8,5,0,3,10,4,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136385 : Forces 13 101 11 [1,8,5,0,3,0,4,7,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step438947 : Forces 13 101 16 [1,8,5,0,3,0,4,7,0,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438948 : Forces 13 101 16 [1,8,5,15,3,0,4,7,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step438949 : Forces 13 101 16 [1,8,5,0,3,15,4,7,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step438950 : Forces 13 101 16 [1,8,5,0,3,0,4,7,15,6,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step419303 : Forces 13 101 15 [1,8,5,0,3,0,4,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step438947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438948⟩, True.intro⟩, step438949⟩, True.intro⟩, True.intro⟩, step438950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378738 : Forces 13 101 14 [1,8,5,0,3,0,4,7,0,6,10,2] [] Required := by
  refine advance 0 3 ?_ step419303
  decide +kernel

theorem step305920 : Forces 13 101 13 [1,8,5,0,3,0,4,7,0,6,10,2] [] Required := by
  refine advance 1 3 ?_ step378738
  decide +kernel

theorem step213171 : Forces 13 101 12 [1,8,5,0,3,0,4,7,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step305920
  decide +kernel

theorem step136386 : Forces 13 101 11 [1,8,5,0,3,0,4,7,0,6,10,2] [] Required := by
  refine advance 6 8 ?_ step213171
  decide +kernel

theorem step76259 : Forces 13 101 10 [1,8,5,0,3,0,4,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step136382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136383⟩, True.intro⟩, step136384⟩, True.intro⟩, True.intro⟩, step136385⟩, True.intro⟩, step136386⟩, True.intro⟩
  decide +kernel

theorem step35938 : Forces 13 101 9 [1,8,5,0,3,0,4,7,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step76259
  decide +kernel

theorem step35939 : Forces 13 101 9 [1,0,5,8,3,0,4,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35940 : Forces 13 101 9 [1,0,5,0,3,8,4,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35941 : Forces 13 101 9 [1,0,5,0,3,0,4,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76260 : Forces 13 101 10 [1,0,5,0,3,0,4,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76261 : Forces 13 101 10 [1,9,5,0,3,0,4,7,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76262 : Forces 13 101 10 [1,0,5,9,3,0,4,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step76263 : Forces 13 101 10 [1,0,5,0,3,9,4,7,0,6,8,2] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step76264 : Forces 13 101 10 [1,0,5,0,3,0,4,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step35942 : Forces 13 101 9 [1,0,5,0,3,0,4,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step76260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76261⟩, True.intro⟩, step76262⟩, True.intro⟩, step76263⟩, True.intro⟩, True.intro⟩, step76264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16045 : Forces 13 101 8 [1,0,5,0,3,0,4,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step35937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35938⟩, True.intro⟩, step35939⟩, True.intro⟩, step35940⟩, True.intro⟩, True.intro⟩, step35941⟩, True.intro⟩, step35942⟩, True.intro⟩
  decide +kernel

theorem step16046 : Forces 13 101 8 [1,0,5,0,3,0,4,0,7,6,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35943 : Forces 13 101 9 [1,0,5,0,3,0,4,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step35944 : Forces 13 101 9 [1,8,5,0,3,0,4,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35945 : Forces 13 101 9 [1,0,5,8,3,0,4,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step35946 : Forces 13 101 9 [1,0,5,0,3,8,4,0,0,6,7,2] [] Required := by
  refine collision 4 7 9 12 15 ?_
  decide +kernel

theorem step136387 : Forces 13 101 11 [1,0,5,0,3,0,4,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136388 : Forces 13 101 11 [1,10,5,0,3,0,4,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step136389 : Forces 13 101 11 [1,0,5,10,3,0,4,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step136390 : Forces 13 101 11 [1,0,5,0,3,10,4,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step136391 : Forces 13 101 11 [1,0,5,0,3,0,4,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76265 : Forces 13 101 10 [1,0,5,0,3,0,4,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step136387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136388⟩, True.intro⟩, step136389⟩, True.intro⟩, step136390⟩, True.intro⟩, True.intro⟩, step136391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35947 : Forces 13 101 9 [1,0,5,0,3,0,4,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step76265
  decide +kernel

theorem step35948 : Forces 13 101 9 [1,0,5,0,3,0,4,0,8,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step16047 : Forces 13 101 8 [1,0,5,0,3,0,4,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35944⟩, True.intro⟩, step35945⟩, True.intro⟩, step35946⟩, True.intro⟩, step35947⟩, step35948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7374 : Forces 13 101 7 [1,0,5,0,3,0,4,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step16041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16042⟩, True.intro⟩, step16043⟩, True.intro⟩, step16044⟩, True.intro⟩, step16045⟩, step16046⟩, True.intro⟩, step16047⟩, True.intro⟩
  decide +kernel

end Pure13L101
