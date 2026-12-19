import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35875 : Forces 13 101 9 [1,5,7,0,3,0,4,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step35876 : Forces 13 101 9 [1,5,7,8,3,0,4,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step35877 : Forces 13 101 9 [1,5,7,0,3,8,4,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step35878 : Forces 13 101 9 [1,5,7,0,3,0,4,8,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step76144 : Forces 13 101 10 [1,5,7,0,3,0,4,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76145 : Forces 13 101 10 [1,5,7,9,3,0,4,0,8,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76146 : Forces 13 101 10 [1,5,7,0,3,9,4,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step76147 : Forces 13 101 10 [1,5,7,0,3,0,4,9,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step136227 : Forces 13 101 11 [1,5,7,0,3,0,4,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136228 : Forces 13 101 11 [1,5,7,10,3,0,4,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step136229 : Forces 13 101 11 [1,5,7,0,3,10,4,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step136230 : Forces 13 101 11 [1,5,7,0,3,0,4,10,8,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136231 : Forces 13 101 11 [1,5,7,0,3,0,4,0,8,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76148 : Forces 13 101 10 [1,5,7,0,3,0,4,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step136227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136228⟩, True.intro⟩, step136229⟩, True.intro⟩, step136230⟩, True.intro⟩, True.intro⟩, step136231⟩, True.intro⟩
  decide +kernel

theorem step136232 : Forces 13 101 11 [1,5,7,0,3,0,4,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136233 : Forces 13 101 11 [1,5,7,10,3,0,4,0,8,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136234 : Forces 13 101 11 [1,5,7,0,3,10,4,0,8,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step438902 : Forces 13 101 16 [1,5,7,0,3,0,4,10,8,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438903 : Forces 13 101 16 [1,5,7,15,3,0,4,10,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step438904 : Forces 13 101 16 [1,5,7,0,3,15,4,10,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step446884 : Forces 13 101 17 [1,5,7,0,3,0,4,10,8,15,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446885 : Forces 13 101 17 [1,5,7,16,3,0,4,10,8,15,9,2] [] Required := by
  refine collision 2 5 9 12 26 ?_
  decide +kernel

theorem step446886 : Forces 13 101 17 [1,5,7,0,3,16,4,10,8,15,9,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step438905 : Forces 13 101 16 [1,5,7,0,3,0,4,10,8,15,9,2] [] Required := by
  refine splitGap ?_ step446884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446885⟩, True.intro⟩, step446886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419223 : Forces 13 101 15 [1,5,7,0,3,0,4,10,8,0,9,2] [] Required := by
  refine splitGap ?_ step438902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438903⟩, True.intro⟩, step438904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378639 : Forces 13 101 14 [1,5,7,0,3,0,4,10,8,0,9,2] [] Required := by
  refine advance 6 8 ?_ step419223
  decide +kernel

theorem step305788 : Forces 13 101 13 [1,5,7,0,3,0,4,10,8,0,9,2] [] Required := by
  refine advance 0 3 ?_ step378639
  decide +kernel

theorem step213024 : Forces 13 101 12 [1,5,7,0,3,0,4,10,8,0,9,2] [] Required := by
  refine advance 1 3 ?_ step305788
  decide +kernel

theorem step136235 : Forces 13 101 11 [1,5,7,0,3,0,4,10,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step213024
  decide +kernel

theorem step419224 : Forces 13 101 15 [1,5,7,0,3,0,4,0,8,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419225 : Forces 13 101 15 [1,5,7,14,3,0,4,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419226 : Forces 13 101 15 [1,5,7,0,3,14,4,0,8,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step419227 : Forces 13 101 15 [1,5,7,0,3,0,4,14,8,10,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step378640 : Forces 13 101 14 [1,5,7,0,3,0,4,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step419224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419225⟩, True.intro⟩, step419226⟩, True.intro⟩, step419227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305789 : Forces 13 101 13 [1,5,7,0,3,0,4,0,8,10,9,2] [] Required := by
  refine advance 0 3 ?_ step378640
  decide +kernel

theorem step213025 : Forces 13 101 12 [1,5,7,0,3,0,4,0,8,10,9,2] [] Required := by
  refine advance 1 3 ?_ step305789
  decide +kernel

theorem step136236 : Forces 13 101 11 [1,5,7,0,3,0,4,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step213025
  decide +kernel

theorem step76149 : Forces 13 101 10 [1,5,7,0,3,0,4,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step136232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136233⟩, True.intro⟩, step136234⟩, True.intro⟩, step136235⟩, True.intro⟩, step136236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35879 : Forces 13 101 9 [1,5,7,0,3,0,4,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step76144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76145⟩, True.intro⟩, step76146⟩, True.intro⟩, step76147⟩, True.intro⟩, step76148⟩, step76149⟩, True.intro⟩
  decide +kernel

theorem step76150 : Forces 13 101 10 [1,5,7,0,3,0,4,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76151 : Forces 13 101 10 [1,5,7,9,3,0,4,0,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76152 : Forces 13 101 10 [1,5,7,0,3,9,4,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step76153 : Forces 13 101 10 [1,5,7,0,3,0,4,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step136237 : Forces 13 101 11 [1,5,7,0,3,0,4,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136238 : Forces 13 101 11 [1,5,7,10,3,0,4,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step136239 : Forces 13 101 11 [1,5,7,0,3,10,4,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step136240 : Forces 13 101 11 [1,5,7,0,3,0,4,10,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136241 : Forces 13 101 11 [1,5,7,0,3,0,4,0,9,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76154 : Forces 13 101 10 [1,5,7,0,3,0,4,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step136237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136238⟩, True.intro⟩, step136239⟩, True.intro⟩, step136240⟩, True.intro⟩, True.intro⟩, step136241⟩, True.intro⟩
  decide +kernel

theorem step136242 : Forces 13 101 11 [1,5,7,0,3,0,4,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step136243 : Forces 13 101 11 [1,5,7,10,3,0,4,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step136244 : Forces 13 101 11 [1,5,7,0,3,10,4,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step438906 : Forces 13 101 16 [1,5,7,0,3,0,4,10,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438907 : Forces 13 101 16 [1,5,7,15,3,0,4,10,0,8,9,2] [] Required := by
  refine priced 10 [(1,p 0x324a50252722398a),(1,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step438908 : Forces 13 101 16 [1,5,7,0,3,15,4,10,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step446887 : Forces 13 101 17 [1,5,7,0,3,0,4,10,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446888 : Forces 13 101 17 [1,5,7,16,3,0,4,10,15,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446889 : Forces 13 101 17 [1,5,7,0,3,16,4,10,15,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step438909 : Forces 13 101 16 [1,5,7,0,3,0,4,10,15,8,9,2] [] Required := by
  refine splitGap ?_ step446887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446888⟩, True.intro⟩, step446889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419228 : Forces 13 101 15 [1,5,7,0,3,0,4,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step438906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438907⟩, True.intro⟩, step438908⟩, True.intro⟩, True.intro⟩, step438909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378641 : Forces 13 101 14 [1,5,7,0,3,0,4,10,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step419228
  decide +kernel

theorem step305790 : Forces 13 101 13 [1,5,7,0,3,0,4,10,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step378641
  decide +kernel

theorem step213026 : Forces 13 101 12 [1,5,7,0,3,0,4,10,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step305790
  decide +kernel

theorem step136245 : Forces 13 101 11 [1,5,7,0,3,0,4,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step213026
  decide +kernel

theorem step419229 : Forces 13 101 15 [1,5,7,0,3,0,4,0,10,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419230 : Forces 13 101 15 [1,5,7,14,3,0,4,0,10,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419231 : Forces 13 101 15 [1,5,7,0,3,14,4,0,10,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step419232 : Forces 13 101 15 [1,5,7,0,3,0,4,14,10,8,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step378642 : Forces 13 101 14 [1,5,7,0,3,0,4,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step419229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419230⟩, True.intro⟩, step419231⟩, True.intro⟩, step419232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305791 : Forces 13 101 13 [1,5,7,0,3,0,4,0,10,8,9,2] [] Required := by
  refine advance 0 3 ?_ step378642
  decide +kernel

theorem step213027 : Forces 13 101 12 [1,5,7,0,3,0,4,0,10,8,9,2] [] Required := by
  refine advance 1 3 ?_ step305791
  decide +kernel

theorem step136246 : Forces 13 101 11 [1,5,7,0,3,0,4,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step213027
  decide +kernel

theorem step76155 : Forces 13 101 10 [1,5,7,0,3,0,4,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step136242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136243⟩, True.intro⟩, step136244⟩, True.intro⟩, step136245⟩, step136246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35880 : Forces 13 101 9 [1,5,7,0,3,0,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step76150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76151⟩, True.intro⟩, step76152⟩, True.intro⟩, step76153⟩, step76154⟩, True.intro⟩, step76155⟩, True.intro⟩
  decide +kernel

theorem step76156 : Forces 13 101 10 [1,5,7,0,3,0,4,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step76157 : Forces 13 101 10 [1,5,7,9,3,0,4,0,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76158 : Forces 13 101 10 [1,5,7,0,3,9,4,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step76159 : Forces 13 101 10 [1,5,7,0,3,0,4,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step213028 : Forces 13 101 12 [1,5,7,0,3,0,4,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213029 : Forces 13 101 12 [1,5,7,11,3,0,4,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step213030 : Forces 13 101 12 [1,5,7,0,3,11,4,0,9,0,8,2] [] Required := by
  refine priced 4999 [(357,p 0xc98a495250712830841478e41862083102),(2143,p 0xa5284210),(357,p 0x5294)] ?_
  decide +kernel

theorem step419233 : Forces 13 101 15 [1,5,7,0,3,0,4,11,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419234 : Forces 13 101 15 [1,5,7,14,3,0,4,11,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step446890 : Forces 13 101 17 [1,5,7,0,3,14,4,11,9,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446891 : Forces 13 101 17 [1,5,7,16,3,14,4,11,9,0,8,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step446892 : Forces 13 101 17 [1,5,7,0,3,14,4,11,9,16,8,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step438910 : Forces 13 101 16 [1,5,7,0,3,14,4,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step446890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419235 : Forces 13 101 15 [1,5,7,0,3,14,4,11,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step438910
  decide +kernel

theorem step419236 : Forces 13 101 15 [1,5,7,0,3,0,4,11,9,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step378643 : Forces 13 101 14 [1,5,7,0,3,0,4,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step419233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419234⟩, True.intro⟩, step419235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305792 : Forces 13 101 13 [1,5,7,0,3,0,4,11,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step378643
  decide +kernel

theorem step213031 : Forces 13 101 12 [1,5,7,0,3,0,4,11,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step305792
  decide +kernel

theorem step419237 : Forces 13 101 15 [1,5,7,0,3,0,4,0,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419238 : Forces 13 101 15 [1,5,7,14,3,0,4,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419239 : Forces 13 101 15 [1,5,7,0,3,14,4,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step438911 : Forces 13 101 16 [1,5,7,0,3,0,4,14,9,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438912 : Forces 13 101 16 [1,5,7,15,3,0,4,14,9,11,8,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step438913 : Forces 13 101 16 [1,5,7,0,3,15,4,14,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step419240 : Forces 13 101 15 [1,5,7,0,3,0,4,14,9,11,8,2] [] Required := by
  refine splitGap ?_ step438911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438912⟩, True.intro⟩, step438913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378644 : Forces 13 101 14 [1,5,7,0,3,0,4,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step419237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419238⟩, True.intro⟩, step419239⟩, True.intro⟩, step419240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305793 : Forces 13 101 13 [1,5,7,0,3,0,4,0,9,11,8,2] [] Required := by
  refine advance 0 3 ?_ step378644
  decide +kernel

theorem step213032 : Forces 13 101 12 [1,5,7,0,3,0,4,0,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step305793
  decide +kernel

theorem step136247 : Forces 13 101 11 [1,5,7,0,3,0,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step213028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213029⟩, True.intro⟩, step213030⟩, True.intro⟩, step213031⟩, True.intro⟩, step213032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76160 : Forces 13 101 10 [1,5,7,0,3,0,4,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136247
  decide +kernel

theorem step213033 : Forces 13 101 12 [1,5,7,0,3,0,4,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step213034 : Forces 13 101 12 [1,5,7,11,3,0,4,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step213035 : Forces 13 101 12 [1,5,7,0,3,11,4,0,0,9,8,2] [] Required := by
  refine priced 9999 [(952,p 0x655290710830841468a41852082902),(477,p 0x5512107162106),(1428,p 0x264210)] ?_
  decide +kernel

theorem step419241 : Forces 13 101 15 [1,5,7,0,3,0,4,11,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419242 : Forces 13 101 15 [1,5,7,14,3,0,4,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419243 : Forces 13 101 15 [1,5,7,0,3,14,4,11,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step446893 : Forces 13 101 17 [1,5,7,0,3,0,4,11,14,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446894 : Forces 13 101 17 [1,5,7,16,3,0,4,11,14,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446895 : Forces 13 101 17 [1,5,7,0,3,16,4,11,14,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step438914 : Forces 13 101 16 [1,5,7,0,3,0,4,11,14,9,8,2] [] Required := by
  refine splitGap ?_ step446893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446894⟩, True.intro⟩, step446895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419244 : Forces 13 101 15 [1,5,7,0,3,0,4,11,14,9,8,2] [] Required := by
  refine advance 6 8 ?_ step438914
  decide +kernel

theorem step378645 : Forces 13 101 14 [1,5,7,0,3,0,4,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step419241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419242⟩, True.intro⟩, step419243⟩, True.intro⟩, True.intro⟩, step419244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305794 : Forces 13 101 13 [1,5,7,0,3,0,4,11,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step378645
  decide +kernel

theorem step213036 : Forces 13 101 12 [1,5,7,0,3,0,4,11,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step305794
  decide +kernel

theorem step419245 : Forces 13 101 15 [1,5,7,0,3,0,4,0,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419246 : Forces 13 101 15 [1,5,7,14,3,0,4,0,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419247 : Forces 13 101 15 [1,5,7,0,3,14,4,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step438915 : Forces 13 101 16 [1,5,7,0,3,0,4,14,11,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438916 : Forces 13 101 16 [1,5,7,15,3,0,4,14,11,9,8,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step438917 : Forces 13 101 16 [1,5,7,0,3,15,4,14,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step419248 : Forces 13 101 15 [1,5,7,0,3,0,4,14,11,9,8,2] [] Required := by
  refine splitGap ?_ step438915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438916⟩, True.intro⟩, step438917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378646 : Forces 13 101 14 [1,5,7,0,3,0,4,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step419245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419246⟩, True.intro⟩, step419247⟩, True.intro⟩, step419248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305795 : Forces 13 101 13 [1,5,7,0,3,0,4,0,11,9,8,2] [] Required := by
  refine advance 0 3 ?_ step378646
  decide +kernel

theorem step213037 : Forces 13 101 12 [1,5,7,0,3,0,4,0,11,9,8,2] [] Required := by
  refine advance 1 3 ?_ step305795
  decide +kernel

theorem step136248 : Forces 13 101 11 [1,5,7,0,3,0,4,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step213033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213034⟩, True.intro⟩, step213035⟩, True.intro⟩, step213036⟩, step213037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76161 : Forces 13 101 10 [1,5,7,0,3,0,4,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136248
  decide +kernel

theorem step35881 : Forces 13 101 9 [1,5,7,0,3,0,4,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step76156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76157⟩, True.intro⟩, step76158⟩, True.intro⟩, step76159⟩, step76160⟩, step76161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16019 : Forces 13 101 8 [1,5,7,0,3,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35876⟩, True.intro⟩, step35877⟩, True.intro⟩, step35878⟩, step35879⟩, step35880⟩, step35881⟩, True.intro⟩
  decide +kernel

theorem step16020 : Forces 13 101 8 [1,5,0,7,3,0,4,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e44831439882c518828c2),(1,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step16021 : Forces 13 101 8 [1,5,0,0,3,7,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(500,p 0xcb2cb2620e29061482913c718838c2),(667,p 0x32caa890838b1c318818c2),(166,p 0xcaaa9084091c318818c2)] ?_
  decide +kernel

theorem step35882 : Forces 13 101 9 [1,5,0,0,3,0,4,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step76162 : Forces 13 101 10 [1,5,8,0,3,0,4,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step76163 : Forces 13 101 10 [1,5,8,9,3,0,4,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step76164 : Forces 13 101 10 [1,5,8,0,3,9,4,7,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step76165 : Forces 13 101 10 [1,5,8,0,3,0,4,7,9,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step136249 : Forces 13 101 11 [1,5,8,0,3,0,4,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136250 : Forces 13 101 11 [1,5,8,10,3,0,4,7,0,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136251 : Forces 13 101 11 [1,5,8,0,3,10,4,7,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136252 : Forces 13 101 11 [1,5,8,0,3,0,4,7,10,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step438918 : Forces 13 101 16 [1,5,8,0,3,0,4,7,0,9,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438919 : Forces 13 101 16 [1,5,8,15,3,0,4,7,0,9,10,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step438920 : Forces 13 101 16 [1,5,8,0,3,15,4,7,0,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step446896 : Forces 13 101 17 [1,5,8,0,3,0,4,7,15,9,10,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446897 : Forces 13 101 17 [1,5,8,16,3,0,4,7,15,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step446898 : Forces 13 101 17 [1,5,8,0,3,16,4,7,15,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step438921 : Forces 13 101 16 [1,5,8,0,3,0,4,7,15,9,10,2] [] Required := by
  refine splitGap ?_ step446896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446897⟩, True.intro⟩, step446898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419249 : Forces 13 101 15 [1,5,8,0,3,0,4,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step438918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438919⟩, True.intro⟩, step438920⟩, True.intro⟩, True.intro⟩, step438921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378647 : Forces 13 101 14 [1,5,8,0,3,0,4,7,0,9,10,2] [] Required := by
  refine advance 0 3 ?_ step419249
  decide +kernel

theorem step305796 : Forces 13 101 13 [1,5,8,0,3,0,4,7,0,9,10,2] [] Required := by
  refine advance 1 3 ?_ step378647
  decide +kernel

theorem step213038 : Forces 13 101 12 [1,5,8,0,3,0,4,7,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step305796
  decide +kernel

theorem step136253 : Forces 13 101 11 [1,5,8,0,3,0,4,7,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step213038
  decide +kernel

theorem step76166 : Forces 13 101 10 [1,5,8,0,3,0,4,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step136249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136250⟩, True.intro⟩, step136251⟩, True.intro⟩, True.intro⟩, step136252⟩, True.intro⟩, step136253⟩, True.intro⟩
  decide +kernel

theorem step76167 : Forces 13 101 10 [1,5,8,0,3,0,4,7,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35883 : Forces 13 101 9 [1,5,8,0,3,0,4,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step76162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76163⟩, True.intro⟩, step76164⟩, True.intro⟩, True.intro⟩, step76165⟩, step76166⟩, step76167⟩, True.intro⟩
  decide +kernel

theorem step35884 : Forces 13 101 9 [1,5,0,8,3,0,4,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35885 : Forces 13 101 9 [1,5,0,0,3,8,4,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35886 : Forces 13 101 9 [1,5,0,0,3,0,4,7,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76168 : Forces 13 101 10 [1,5,0,0,3,0,4,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136254 : Forces 13 101 11 [1,5,9,0,3,0,4,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136255 : Forces 13 101 11 [1,5,9,10,3,0,4,7,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x64c5a8c98940c49ca9262883103186),(689,p 0x3262d45ca4a0524e4483143988),(173,p 0x62d6)] ?_
  decide +kernel

theorem step136256 : Forces 13 101 11 [1,5,9,0,3,10,4,7,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136257 : Forces 13 101 11 [1,5,9,0,3,0,4,7,10,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step378648 : Forces 13 101 14 [1,5,9,0,3,0,4,7,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378649 : Forces 13 101 14 [1,5,9,13,3,0,4,7,0,8,10,2] [] Required := by
  refine priced 5001 [(469,p 0x64b4a0524e4483143988),(156,p 0x54a4a04a4e4483143988)] ?_
  decide +kernel

theorem step378650 : Forces 13 101 14 [1,5,9,0,3,13,4,7,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step378651 : Forces 13 101 14 [1,5,9,0,3,0,4,7,13,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step305797 : Forces 13 101 13 [1,5,9,0,3,0,4,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step378648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378649⟩, True.intro⟩, step378650⟩, True.intro⟩, True.intro⟩, step378651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213039 : Forces 13 101 12 [1,5,9,0,3,0,4,7,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step305797
  decide +kernel

theorem step136258 : Forces 13 101 11 [1,5,9,0,3,0,4,7,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step213039
  decide +kernel

theorem step76169 : Forces 13 101 10 [1,5,9,0,3,0,4,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step136254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136255⟩, True.intro⟩, step136256⟩, True.intro⟩, True.intro⟩, step136257⟩, True.intro⟩, step136258⟩, True.intro⟩
  decide +kernel

theorem step76170 : Forces 13 101 10 [1,5,0,9,3,0,4,7,0,8,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step76171 : Forces 13 101 10 [1,5,0,0,3,9,4,7,0,8,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76172 : Forces 13 101 10 [1,5,0,0,3,0,4,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76173 : Forces 13 101 10 [1,5,0,0,3,0,4,7,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35887 : Forces 13 101 9 [1,5,0,0,3,0,4,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step76168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76169⟩, step76170⟩, True.intro⟩, step76171⟩, True.intro⟩, True.intro⟩, step76172⟩, True.intro⟩, step76173⟩, True.intro⟩
  decide +kernel

theorem step76174 : Forces 13 101 10 [1,5,0,0,3,0,4,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step305798 : Forces 13 101 13 [1,5,9,0,3,0,4,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step305799 : Forces 13 101 13 [1,5,9,12,3,0,4,7,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step305800 : Forces 13 101 13 [1,5,9,0,3,12,4,7,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step378652 : Forces 13 101 14 [1,5,9,0,3,0,4,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378653 : Forces 13 101 14 [1,5,9,13,3,0,4,7,12,0,8,2] [] Required := by
  refine priced 10001 [(278,p 0xc98a48a520528e4483143988),(833,p 0xc98a48a520528e4483143188),(278,p 0x3252924483143188)] ?_
  decide +kernel

theorem step378654 : Forces 13 101 14 [1,5,9,0,3,13,4,7,12,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step378655 : Forces 13 101 14 [1,5,9,0,3,0,4,7,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step305801 : Forces 13 101 13 [1,5,9,0,3,0,4,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step378652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378653⟩, True.intro⟩, step378654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378656 : Forces 13 101 14 [1,5,9,0,3,0,4,7,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378657 : Forces 13 101 14 [1,5,9,13,3,0,4,7,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step378658 : Forces 13 101 14 [1,5,9,0,3,13,4,7,0,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step378659 : Forces 13 101 14 [1,5,9,0,3,0,4,7,13,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step305802 : Forces 13 101 13 [1,5,9,0,3,0,4,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step378656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378657⟩, True.intro⟩, step378658⟩, True.intro⟩, True.intro⟩, step378659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213040 : Forces 13 101 12 [1,5,9,0,3,0,4,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step305798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305799⟩, True.intro⟩, step305800⟩, True.intro⟩, True.intro⟩, step305801⟩, step305802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136259 : Forces 13 101 11 [1,5,9,0,3,0,4,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step213040
  decide +kernel

theorem step76175 : Forces 13 101 10 [1,5,9,0,3,0,4,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136259
  decide +kernel

theorem step76176 : Forces 13 101 10 [1,5,0,9,3,0,4,7,0,0,8,2] [] Required := by
  refine priced 10004 [(132,p 0x1964c4a0624e4c8314418834518828c2),(394,p 0x1964b4a0524e4c8314418834518828c2),(132,p 0x1964b4a0524e44831439882c518828c2),(395,p 0x1964a4a0524e44831439882c518828c2),(526,p 0x5294)] ?_
  decide +kernel

theorem step76177 : Forces 13 101 10 [1,5,0,0,3,9,4,7,0,0,8,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0524e25261292913c618830c2),(1250,p 0x32a92940d1c318818c2),(833,p 0x5494a418c6),(417,p 0x4a52)] ?_
  decide +kernel

theorem step76178 : Forces 13 101 10 [1,5,0,0,3,0,4,7,9,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step305803 : Forces 13 101 13 [1,5,0,0,3,0,4,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step305804 : Forces 13 101 13 [1,5,12,0,3,0,4,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378660 : Forces 13 101 14 [1,5,0,12,3,0,4,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378661 : Forces 13 101 14 [1,5,13,12,3,0,4,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378662 : Forces 13 101 14 [1,5,0,12,3,13,4,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378663 : Forces 13 101 14 [1,5,0,12,3,0,4,7,13,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305805 : Forces 13 101 13 [1,5,0,12,3,0,4,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step378660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378661⟩, True.intro⟩, True.intro⟩, step378662⟩, True.intro⟩, True.intro⟩, step378663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305806 : Forces 13 101 13 [1,5,0,0,3,12,4,7,0,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step305807 : Forces 13 101 13 [1,5,0,0,3,0,4,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step213041 : Forces 13 101 12 [1,5,0,0,3,0,4,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step305803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305804⟩, step305805⟩, True.intro⟩, step305806⟩, True.intro⟩, True.intro⟩, step305807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136260 : Forces 13 101 11 [1,5,0,0,3,0,4,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step213041
  decide +kernel

theorem step76179 : Forces 13 101 10 [1,5,0,0,3,0,4,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136260
  decide +kernel

theorem step35888 : Forces 13 101 9 [1,5,0,0,3,0,4,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step76174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76175⟩, step76176⟩, True.intro⟩, step76177⟩, True.intro⟩, True.intro⟩, step76178⟩, step76179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16022 : Forces 13 101 8 [1,5,0,0,3,0,4,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step35882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35883⟩, step35884⟩, True.intro⟩, step35885⟩, True.intro⟩, True.intro⟩, step35886⟩, step35887⟩, step35888⟩, True.intro⟩
  decide +kernel

end Pure13L101
