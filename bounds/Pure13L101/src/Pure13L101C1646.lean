import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88744 : Forces 13 101 10 [1,6,0,0,0,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step151227 : Forces 13 101 11 [1,6,9,0,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step231120 : Forces 13 101 12 [1,6,9,10,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step391938 : Forces 13 101 14 [1,6,9,10,11,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step391939 : Forces 13 101 14 [1,6,9,10,11,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step391940 : Forces 13 101 14 [1,6,9,10,11,0,4,8,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step391941 : Forces 13 101 14 [1,6,9,10,11,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325433 : Forces 13 101 13 [1,6,9,10,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391939⟩, True.intro⟩, True.intro⟩, step391940⟩, step391941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231121 : Forces 13 101 12 [1,6,9,10,11,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325433
  decide +kernel

theorem step231122 : Forces 13 101 12 [1,6,9,10,0,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231123 : Forces 13 101 12 [1,6,9,10,0,0,4,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step231124 : Forces 13 101 12 [1,6,9,10,0,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151228 : Forces 13 101 11 [1,6,9,10,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231121⟩, step231122⟩, True.intro⟩, True.intro⟩, step231123⟩, step231124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231125 : Forces 13 101 12 [1,6,9,0,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step391942 : Forces 13 101 14 [1,6,9,11,10,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step391943 : Forces 13 101 14 [1,6,9,11,10,13,4,8,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step391944 : Forces 13 101 14 [1,6,9,11,10,0,4,8,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step391945 : Forces 13 101 14 [1,6,9,11,10,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325434 : Forces 13 101 13 [1,6,9,11,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391943⟩, True.intro⟩, True.intro⟩, step391944⟩, step391945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231126 : Forces 13 101 12 [1,6,9,11,10,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325434
  decide +kernel

theorem step231127 : Forces 13 101 12 [1,6,9,0,10,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step391946 : Forces 13 101 14 [1,6,9,0,10,0,4,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step391947 : Forces 13 101 14 [1,6,9,13,10,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step391948 : Forces 13 101 14 [1,6,9,0,10,13,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step391949 : Forces 13 101 14 [1,6,9,0,10,0,4,8,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325435 : Forces 13 101 13 [1,6,9,0,10,0,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step391946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391947⟩, True.intro⟩, step391948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231128 : Forces 13 101 12 [1,6,9,0,10,0,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325435
  decide +kernel

theorem step231129 : Forces 13 101 12 [1,6,9,0,10,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151229 : Forces 13 101 11 [1,6,9,0,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231126⟩, True.intro⟩, step231127⟩, True.intro⟩, True.intro⟩, step231128⟩, step231129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151230 : Forces 13 101 11 [1,6,9,0,0,10,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x192529162108),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step231130 : Forces 13 101 12 [1,6,9,0,0,0,4,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step391950 : Forces 13 101 14 [1,6,9,11,0,0,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step426995 : Forces 13 101 15 [1,6,9,11,13,0,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step426996 : Forces 13 101 15 [1,6,9,11,13,14,4,8,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step426997 : Forces 13 101 15 [1,6,9,11,13,0,4,8,10,14,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step391951 : Forces 13 101 14 [1,6,9,11,13,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step426995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426998 : Forces 13 101 15 [1,6,9,11,0,13,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426999 : Forces 13 101 15 [1,6,9,11,14,13,4,8,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step427000 : Forces 13 101 15 [1,6,9,11,0,13,4,8,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step391952 : Forces 13 101 14 [1,6,9,11,0,13,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step426998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391953 : Forces 13 101 14 [1,6,9,11,0,0,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325436 : Forces 13 101 13 [1,6,9,11,0,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step391950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391951⟩, step391952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231131 : Forces 13 101 12 [1,6,9,11,0,0,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325436
  decide +kernel

theorem step391954 : Forces 13 101 14 [1,6,9,0,11,0,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step391955 : Forces 13 101 14 [1,6,9,13,11,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step427001 : Forces 13 101 15 [1,6,9,0,11,13,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427002 : Forces 13 101 15 [1,6,9,14,11,13,4,8,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step427003 : Forces 13 101 15 [1,6,9,0,11,13,4,8,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step391956 : Forces 13 101 14 [1,6,9,0,11,13,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step427001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391957 : Forces 13 101 14 [1,6,9,0,11,0,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325437 : Forces 13 101 13 [1,6,9,0,11,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step391954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391955⟩, True.intro⟩, step391956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231132 : Forces 13 101 12 [1,6,9,0,11,0,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325437
  decide +kernel

theorem step231133 : Forces 13 101 12 [1,6,9,0,0,11,4,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231134 : Forces 13 101 12 [1,6,9,0,0,0,4,8,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151231 : Forces 13 101 11 [1,6,9,0,0,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step231130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231131⟩, step231132⟩, step231133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151232 : Forces 13 101 11 [1,6,9,0,0,0,4,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88745 : Forces 13 101 10 [1,6,9,0,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151228⟩, step151229⟩, step151230⟩, True.intro⟩, True.intro⟩, step151231⟩, step151232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151233 : Forces 13 101 11 [1,6,0,9,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step231135 : Forces 13 101 12 [1,6,10,9,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step391958 : Forces 13 101 14 [1,6,10,9,11,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step391959 : Forces 13 101 14 [1,6,10,9,11,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step391960 : Forces 13 101 14 [1,6,10,9,11,0,4,8,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step391961 : Forces 13 101 14 [1,6,10,9,11,0,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325438 : Forces 13 101 13 [1,6,10,9,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391959⟩, True.intro⟩, True.intro⟩, step391960⟩, step391961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231136 : Forces 13 101 12 [1,6,10,9,11,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325438
  decide +kernel

theorem step231137 : Forces 13 101 12 [1,6,10,9,0,11,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step231138 : Forces 13 101 12 [1,6,10,9,0,0,4,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step231139 : Forces 13 101 12 [1,6,10,9,0,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151234 : Forces 13 101 11 [1,6,10,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231136⟩, step231137⟩, True.intro⟩, True.intro⟩, step231138⟩, step231139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231140 : Forces 13 101 12 [1,6,0,9,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step391962 : Forces 13 101 14 [1,6,11,9,10,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step391963 : Forces 13 101 14 [1,6,11,9,10,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step427004 : Forces 13 101 15 [1,6,11,9,10,0,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427005 : Forces 13 101 15 [1,6,11,9,10,14,4,8,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step427006 : Forces 13 101 15 [1,6,11,9,10,0,4,8,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391964 : Forces 13 101 14 [1,6,11,9,10,0,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391965 : Forces 13 101 14 [1,6,11,9,10,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325439 : Forces 13 101 13 [1,6,11,9,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391963⟩, True.intro⟩, True.intro⟩, step391964⟩, step391965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231141 : Forces 13 101 12 [1,6,11,9,10,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325439
  decide +kernel

theorem step391966 : Forces 13 101 14 [1,6,0,9,10,11,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391967 : Forces 13 101 14 [1,6,13,9,10,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391968 : Forces 13 101 14 [1,6,0,9,10,11,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step427007 : Forces 13 101 15 [1,6,0,9,10,11,4,8,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427008 : Forces 13 101 15 [1,6,14,9,10,11,4,8,0,13,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427009 : Forces 13 101 15 [1,6,0,9,10,11,4,8,14,13,3,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step391969 : Forces 13 101 14 [1,6,0,9,10,11,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step427007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325440 : Forces 13 101 13 [1,6,0,9,10,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391968⟩, step391969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231142 : Forces 13 101 12 [1,6,0,9,10,11,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325440
  decide +kernel

theorem step231143 : Forces 13 101 12 [1,6,0,9,10,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step391970 : Forces 13 101 14 [1,6,0,9,10,0,4,8,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step391971 : Forces 13 101 14 [1,6,13,9,10,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442503 : Forces 13 101 16 [1,6,0,9,10,13,4,8,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450843 : Forces 13 101 19 [1,6,15,9,10,13,4,8,0,11,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450844 : Forces 13 101 19 [1,6,15,9,10,13,4,8,18,11,3,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step450381 : Forces 13 101 18 [1,6,15,9,10,13,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step450843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448698 : Forces 13 101 17 [1,6,15,9,10,13,4,8,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step450381
  decide +kernel

theorem step442504 : Forces 13 101 16 [1,6,15,9,10,13,4,8,0,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448698
  decide +kernel

theorem step442505 : Forces 13 101 16 [1,6,0,9,10,13,4,8,15,11,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step427010 : Forces 13 101 15 [1,6,0,9,10,13,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step442503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391972 : Forces 13 101 14 [1,6,0,9,10,13,4,8,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427010
  decide +kernel

theorem step442506 : Forces 13 101 16 [1,6,0,9,10,0,4,8,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442507 : Forces 13 101 16 [1,6,15,9,10,0,4,8,13,11,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442508 : Forces 13 101 16 [1,6,0,9,10,15,4,8,13,11,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step427011 : Forces 13 101 15 [1,6,0,9,10,0,4,8,13,11,3,2] [] Required := by
  refine splitGap ?_ step442506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442507⟩, True.intro⟩, True.intro⟩, step442508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391973 : Forces 13 101 14 [1,6,0,9,10,0,4,8,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427011
  decide +kernel

theorem step325441 : Forces 13 101 13 [1,6,0,9,10,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step391970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391971⟩, True.intro⟩, True.intro⟩, step391972⟩, True.intro⟩, True.intro⟩, step391973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231144 : Forces 13 101 12 [1,6,0,9,10,0,4,8,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step325441
  decide +kernel

theorem step151235 : Forces 13 101 11 [1,6,0,9,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231141⟩, True.intro⟩, True.intro⟩, step231142⟩, True.intro⟩, True.intro⟩, step231143⟩, step231144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231145 : Forces 13 101 12 [1,6,0,9,0,10,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step391974 : Forces 13 101 14 [1,6,11,9,0,10,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391975 : Forces 13 101 14 [1,6,11,9,13,10,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step442509 : Forces 13 101 16 [1,6,11,9,0,10,4,8,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442510 : Forces 13 101 16 [1,6,11,9,15,10,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step442511 : Forces 13 101 16 [1,6,11,9,0,10,4,8,13,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step427012 : Forces 13 101 15 [1,6,11,9,0,10,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step442509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391976 : Forces 13 101 14 [1,6,11,9,0,10,4,8,13,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427012
  decide +kernel

theorem step391977 : Forces 13 101 14 [1,6,11,9,0,10,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325442 : Forces 13 101 13 [1,6,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391976⟩, step391977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231146 : Forces 13 101 12 [1,6,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325442
  decide +kernel

theorem step391978 : Forces 13 101 14 [1,6,0,9,11,10,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391979 : Forces 13 101 14 [1,6,13,9,11,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step391980 : Forces 13 101 14 [1,6,0,9,11,10,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step442512 : Forces 13 101 16 [1,6,0,9,11,10,4,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442513 : Forces 13 101 16 [1,6,15,9,11,10,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step442514 : Forces 13 101 16 [1,6,0,9,11,10,4,8,15,13,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step427013 : Forces 13 101 15 [1,6,0,9,11,10,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step442512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391981 : Forces 13 101 14 [1,6,0,9,11,10,4,8,0,13,3,2] [] Required := by
  refine advance 5 7 ?_ step427013
  decide +kernel

theorem step325443 : Forces 13 101 13 [1,6,0,9,11,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391980⟩, step391981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231147 : Forces 13 101 12 [1,6,0,9,11,10,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325443
  decide +kernel

theorem step391982 : Forces 13 101 14 [1,6,0,9,0,10,4,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391983 : Forces 13 101 14 [1,6,13,9,0,10,4,8,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step391984 : Forces 13 101 14 [1,6,0,9,13,10,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step391985 : Forces 13 101 14 [1,6,0,9,0,10,4,8,11,13,3,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step325444 : Forces 13 101 13 [1,6,0,9,0,10,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step391982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391983⟩, True.intro⟩, step391984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231148 : Forces 13 101 12 [1,6,0,9,0,10,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325444
  decide +kernel

theorem step231149 : Forces 13 101 12 [1,6,0,9,0,10,4,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151236 : Forces 13 101 11 [1,6,0,9,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231146⟩, True.intro⟩, step231147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231148⟩, step231149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231150 : Forces 13 101 12 [1,6,0,9,0,0,4,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231151 : Forces 13 101 12 [1,6,11,9,0,0,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step391986 : Forces 13 101 14 [1,6,0,9,11,0,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step391987 : Forces 13 101 14 [1,6,13,9,11,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step427014 : Forces 13 101 15 [1,6,0,9,11,13,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427015 : Forces 13 101 15 [1,6,14,9,11,13,4,8,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step427016 : Forces 13 101 15 [1,6,0,9,11,13,4,8,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step391988 : Forces 13 101 14 [1,6,0,9,11,13,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step427014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391989 : Forces 13 101 14 [1,6,0,9,11,0,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325445 : Forces 13 101 13 [1,6,0,9,11,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step391986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391987⟩, True.intro⟩, True.intro⟩, step391988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231152 : Forces 13 101 12 [1,6,0,9,11,0,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325445
  decide +kernel

theorem step391990 : Forces 13 101 14 [1,6,0,9,0,11,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391991 : Forces 13 101 14 [1,6,13,9,0,11,4,8,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step391992 : Forces 13 101 14 [1,6,0,9,13,11,4,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step391993 : Forces 13 101 14 [1,6,0,9,0,11,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325446 : Forces 13 101 13 [1,6,0,9,0,11,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step391990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391991⟩, True.intro⟩, step391992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231153 : Forces 13 101 12 [1,6,0,9,0,11,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325446
  decide +kernel

theorem step231154 : Forces 13 101 12 [1,6,0,9,0,0,4,8,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151237 : Forces 13 101 11 [1,6,0,9,0,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step231150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231151⟩, True.intro⟩, step231152⟩, step231153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151238 : Forces 13 101 11 [1,6,0,9,0,0,4,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step88746 : Forces 13 101 10 [1,6,0,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151234⟩, True.intro⟩, step151235⟩, step151236⟩, True.intro⟩, True.intro⟩, step151237⟩, step151238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151239 : Forces 13 101 11 [1,6,0,0,9,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step231155 : Forces 13 101 12 [1,6,10,0,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step391994 : Forces 13 101 14 [1,6,10,11,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step391995 : Forces 13 101 14 [1,6,10,11,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step391996 : Forces 13 101 14 [1,6,10,11,9,0,4,8,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step391997 : Forces 13 101 14 [1,6,10,11,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325447 : Forces 13 101 13 [1,6,10,11,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391995⟩, True.intro⟩, True.intro⟩, step391996⟩, step391997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231156 : Forces 13 101 12 [1,6,10,11,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325447
  decide +kernel

theorem step391998 : Forces 13 101 14 [1,6,10,0,9,11,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step391999 : Forces 13 101 14 [1,6,10,13,9,11,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427017 : Forces 13 101 15 [1,6,10,0,9,11,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427018 : Forces 13 101 15 [1,6,10,14,9,11,4,8,13,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step427019 : Forces 13 101 15 [1,6,10,0,9,11,4,8,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392000 : Forces 13 101 14 [1,6,10,0,9,11,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392001 : Forces 13 101 14 [1,6,10,0,9,11,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325448 : Forces 13 101 13 [1,6,10,0,9,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step391998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392000⟩, step392001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231157 : Forces 13 101 12 [1,6,10,0,9,11,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325448
  decide +kernel

theorem step392002 : Forces 13 101 14 [1,6,10,0,9,0,4,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392003 : Forces 13 101 14 [1,6,10,13,9,0,4,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step392004 : Forces 13 101 14 [1,6,10,0,9,13,4,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step392005 : Forces 13 101 14 [1,6,10,0,9,0,4,8,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325449 : Forces 13 101 13 [1,6,10,0,9,0,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step392002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392003⟩, True.intro⟩, step392004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231158 : Forces 13 101 12 [1,6,10,0,9,0,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325449
  decide +kernel

theorem step231159 : Forces 13 101 12 [1,6,10,0,9,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151240 : Forces 13 101 11 [1,6,10,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231156⟩, True.intro⟩, step231157⟩, True.intro⟩, True.intro⟩, step231158⟩, step231159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231160 : Forces 13 101 12 [1,6,0,10,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392006 : Forces 13 101 14 [1,6,11,10,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392007 : Forces 13 101 14 [1,6,11,10,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step392008 : Forces 13 101 14 [1,6,11,10,9,0,4,8,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step392009 : Forces 13 101 14 [1,6,11,10,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325450 : Forces 13 101 13 [1,6,11,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392007⟩, True.intro⟩, True.intro⟩, step392008⟩, step392009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231161 : Forces 13 101 12 [1,6,11,10,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325450
  decide +kernel

theorem step392010 : Forces 13 101 14 [1,6,0,10,9,11,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392011 : Forces 13 101 14 [1,6,13,10,9,11,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427020 : Forces 13 101 15 [1,6,0,10,9,11,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427021 : Forces 13 101 15 [1,6,14,10,9,11,4,8,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step427022 : Forces 13 101 15 [1,6,0,10,9,11,4,8,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step392012 : Forces 13 101 14 [1,6,0,10,9,11,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427023 : Forces 13 101 15 [1,6,0,10,9,11,4,8,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427024 : Forces 13 101 15 [1,6,14,10,9,11,4,8,0,13,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step427025 : Forces 13 101 15 [1,6,0,10,9,11,4,8,14,13,3,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step392013 : Forces 13 101 14 [1,6,0,10,9,11,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step427023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325451 : Forces 13 101 13 [1,6,0,10,9,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392012⟩, step392013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231162 : Forces 13 101 12 [1,6,0,10,9,11,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325451
  decide +kernel

theorem step231163 : Forces 13 101 12 [1,6,0,10,9,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step392014 : Forces 13 101 14 [1,6,0,10,9,0,4,8,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392015 : Forces 13 101 14 [1,6,13,10,9,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442515 : Forces 13 101 16 [1,6,0,10,9,13,4,8,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442516 : Forces 13 101 16 [1,6,15,10,9,13,4,8,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442517 : Forces 13 101 16 [1,6,0,10,9,13,4,8,15,11,3,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step427026 : Forces 13 101 15 [1,6,0,10,9,13,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step442515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392016 : Forces 13 101 14 [1,6,0,10,9,13,4,8,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427026
  decide +kernel

theorem step442518 : Forces 13 101 16 [1,6,0,10,9,0,4,8,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442519 : Forces 13 101 16 [1,6,15,10,9,0,4,8,13,11,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step442520 : Forces 13 101 16 [1,6,0,10,9,15,4,8,13,11,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step427027 : Forces 13 101 15 [1,6,0,10,9,0,4,8,13,11,3,2] [] Required := by
  refine splitGap ?_ step442518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442519⟩, True.intro⟩, True.intro⟩, step442520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392017 : Forces 13 101 14 [1,6,0,10,9,0,4,8,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427027
  decide +kernel

theorem step325452 : Forces 13 101 13 [1,6,0,10,9,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step392014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392015⟩, True.intro⟩, True.intro⟩, step392016⟩, True.intro⟩, True.intro⟩, step392017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231164 : Forces 13 101 12 [1,6,0,10,9,0,4,8,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step325452
  decide +kernel

theorem step151241 : Forces 13 101 11 [1,6,0,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231161⟩, True.intro⟩, True.intro⟩, step231162⟩, True.intro⟩, True.intro⟩, step231163⟩, step231164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231165 : Forces 13 101 12 [1,6,0,0,9,10,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231166 : Forces 13 101 12 [1,6,11,0,9,10,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step392018 : Forces 13 101 14 [1,6,0,11,9,10,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392019 : Forces 13 101 14 [1,6,13,11,9,10,4,8,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step442521 : Forces 13 101 16 [1,6,0,11,9,10,4,8,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442522 : Forces 13 101 16 [1,6,15,11,9,10,4,8,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step442523 : Forces 13 101 16 [1,6,0,11,9,10,4,8,13,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427028 : Forces 13 101 15 [1,6,0,11,9,10,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step442521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392020 : Forces 13 101 14 [1,6,0,11,9,10,4,8,13,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427028
  decide +kernel

theorem step442524 : Forces 13 101 16 [1,6,0,11,9,10,4,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442525 : Forces 13 101 16 [1,6,15,11,9,10,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step442526 : Forces 13 101 16 [1,6,0,11,9,10,4,8,15,13,3,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step427029 : Forces 13 101 15 [1,6,0,11,9,10,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step442524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392021 : Forces 13 101 14 [1,6,0,11,9,10,4,8,0,13,3,2] [] Required := by
  refine advance 5 7 ?_ step427029
  decide +kernel

theorem step325453 : Forces 13 101 13 [1,6,0,11,9,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392020⟩, step392021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231167 : Forces 13 101 12 [1,6,0,11,9,10,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325453
  decide +kernel

theorem step231168 : Forces 13 101 12 [1,6,0,0,9,10,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231169 : Forces 13 101 12 [1,6,0,0,9,10,4,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151242 : Forces 13 101 11 [1,6,0,0,9,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231166⟩, step231167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231168⟩, step231169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231170 : Forces 13 101 12 [1,6,0,0,9,0,4,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231171 : Forces 13 101 12 [1,6,11,0,9,0,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step392022 : Forces 13 101 14 [1,6,0,11,9,0,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392023 : Forces 13 101 14 [1,6,13,11,9,0,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392024 : Forces 13 101 14 [1,6,0,11,9,13,4,8,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step392025 : Forces 13 101 14 [1,6,0,11,9,0,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325454 : Forces 13 101 13 [1,6,0,11,9,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step392022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392023⟩, True.intro⟩, True.intro⟩, step392024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231172 : Forces 13 101 12 [1,6,0,11,9,0,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325454
  decide +kernel

theorem step392026 : Forces 13 101 14 [1,6,0,0,9,11,4,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step392027 : Forces 13 101 14 [1,6,13,0,9,11,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step392028 : Forces 13 101 14 [1,6,0,13,9,11,4,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step392029 : Forces 13 101 14 [1,6,0,0,9,11,4,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step325455 : Forces 13 101 13 [1,6,0,0,9,11,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step392026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392027⟩, step392028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231173 : Forces 13 101 12 [1,6,0,0,9,11,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325455
  decide +kernel

theorem step231174 : Forces 13 101 12 [1,6,0,0,9,0,4,8,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151243 : Forces 13 101 11 [1,6,0,0,9,0,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step231170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231171⟩, step231172⟩, True.intro⟩, step231173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151244 : Forces 13 101 11 [1,6,0,0,9,0,4,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step88747 : Forces 13 101 10 [1,6,0,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151240⟩, step151241⟩, True.intro⟩, step151242⟩, True.intro⟩, True.intro⟩, step151243⟩, step151244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151245 : Forces 13 101 11 [1,6,0,0,0,9,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step151246 : Forces 13 101 11 [1,6,10,0,0,9,4,8,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step231175 : Forces 13 101 12 [1,6,0,10,0,9,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step231176 : Forces 13 101 12 [1,6,11,10,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step231177 : Forces 13 101 12 [1,6,0,10,11,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step427030 : Forces 13 101 15 [1,6,0,10,0,9,4,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427031 : Forces 13 101 15 [1,6,14,10,0,9,4,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step427032 : Forces 13 101 15 [1,6,0,10,14,9,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step427033 : Forces 13 101 15 [1,6,0,10,0,9,4,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392030 : Forces 13 101 14 [1,6,0,10,0,9,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step427030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427031⟩, True.intro⟩, step427032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325456 : Forces 13 101 13 [1,6,0,10,0,9,4,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392030
  decide +kernel

theorem step231178 : Forces 13 101 12 [1,6,0,10,0,9,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325456
  decide +kernel

theorem step231179 : Forces 13 101 12 [1,6,0,10,0,9,4,8,0,11,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step151247 : Forces 13 101 11 [1,6,0,10,0,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231176⟩, True.intro⟩, step231177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231178⟩, step231179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231180 : Forces 13 101 12 [1,6,0,0,10,9,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231181 : Forces 13 101 12 [1,6,11,0,10,9,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step231182 : Forces 13 101 12 [1,6,0,11,10,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step231183 : Forces 13 101 12 [1,6,0,0,10,9,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231184 : Forces 13 101 12 [1,6,0,0,10,9,4,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step151248 : Forces 13 101 11 [1,6,0,0,10,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231181⟩, step231182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231183⟩, step231184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231185 : Forces 13 101 12 [1,6,0,0,0,9,4,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step231186 : Forces 13 101 12 [1,6,11,0,0,9,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step427034 : Forces 13 101 15 [1,6,0,11,0,9,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427035 : Forces 13 101 15 [1,6,14,11,0,9,4,8,10,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step442527 : Forces 13 101 16 [1,6,0,11,14,9,4,8,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442528 : Forces 13 101 16 [1,6,15,11,14,9,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442529 : Forces 13 101 16 [1,6,0,11,14,9,4,8,10,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step427036 : Forces 13 101 15 [1,6,0,11,14,9,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step442527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427037 : Forces 13 101 15 [1,6,0,11,0,9,4,8,10,14,3,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step392031 : Forces 13 101 14 [1,6,0,11,0,9,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step427034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427035⟩, True.intro⟩, step427036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325457 : Forces 13 101 13 [1,6,0,11,0,9,4,8,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392031
  decide +kernel

theorem step231187 : Forces 13 101 12 [1,6,0,11,0,9,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325457
  decide +kernel

theorem step427038 : Forces 13 101 15 [1,6,0,0,11,9,4,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step427039 : Forces 13 101 15 [1,6,14,0,11,9,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step442530 : Forces 13 101 16 [1,6,0,14,11,9,4,8,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442531 : Forces 13 101 16 [1,6,15,14,11,9,4,8,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442532 : Forces 13 101 16 [1,6,0,14,11,9,4,8,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427040 : Forces 13 101 15 [1,6,0,14,11,9,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step442530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427041 : Forces 13 101 15 [1,6,0,0,11,9,4,8,10,14,3,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step392032 : Forces 13 101 14 [1,6,0,0,11,9,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step427038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427039⟩, step427040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325458 : Forces 13 101 13 [1,6,0,0,11,9,4,8,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392032
  decide +kernel

theorem step231188 : Forces 13 101 12 [1,6,0,0,11,9,4,8,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325458
  decide +kernel

theorem step231189 : Forces 13 101 12 [1,6,0,0,0,9,4,8,10,11,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step151249 : Forces 13 101 11 [1,6,0,0,0,9,4,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step231185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231186⟩, step231187⟩, step231188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151250 : Forces 13 101 11 [1,6,0,0,0,9,4,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88748 : Forces 13 101 10 [1,6,0,0,0,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151246⟩, step151247⟩, step151248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151249⟩, step151250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151251 : Forces 13 101 11 [1,6,0,0,0,0,4,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step151252 : Forces 13 101 11 [1,6,10,0,0,0,4,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step231190 : Forces 13 101 12 [1,6,0,10,0,0,4,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231191 : Forces 13 101 12 [1,6,11,10,0,0,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step231192 : Forces 13 101 12 [1,6,0,10,11,0,4,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step392033 : Forces 13 101 14 [1,6,0,10,0,11,4,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392034 : Forces 13 101 14 [1,6,13,10,0,11,4,8,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step392035 : Forces 13 101 14 [1,6,0,10,13,11,4,8,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392036 : Forces 13 101 14 [1,6,0,10,0,11,4,8,9,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step325459 : Forces 13 101 13 [1,6,0,10,0,11,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step392033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392034⟩, True.intro⟩, step392035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231193 : Forces 13 101 12 [1,6,0,10,0,11,4,8,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325459
  decide +kernel

theorem step231194 : Forces 13 101 12 [1,6,0,10,0,0,4,8,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151253 : Forces 13 101 11 [1,6,0,10,0,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step231190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231191⟩, True.intro⟩, step231192⟩, step231193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231195 : Forces 13 101 12 [1,6,0,0,10,0,4,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step231196 : Forces 13 101 12 [1,6,11,0,10,0,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step231197 : Forces 13 101 12 [1,6,0,11,10,0,4,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step231198 : Forces 13 101 12 [1,6,0,0,10,11,4,8,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step231199 : Forces 13 101 12 [1,6,0,0,10,0,4,8,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151254 : Forces 13 101 11 [1,6,0,0,10,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step231195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231196⟩, step231197⟩, True.intro⟩, step231198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231200 : Forces 13 101 12 [1,6,0,0,0,10,4,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step231201 : Forces 13 101 12 [1,6,11,0,0,10,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step392037 : Forces 13 101 14 [1,6,0,11,0,10,4,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392038 : Forces 13 101 14 [1,6,13,11,0,10,4,8,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step442533 : Forces 13 101 16 [1,6,0,11,13,10,4,8,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442534 : Forces 13 101 16 [1,6,15,11,13,10,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step442535 : Forces 13 101 16 [1,6,0,11,13,10,4,8,9,15,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step427042 : Forces 13 101 15 [1,6,0,11,13,10,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step442533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392039 : Forces 13 101 14 [1,6,0,11,13,10,4,8,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427042
  decide +kernel

theorem step392040 : Forces 13 101 14 [1,6,0,11,0,10,4,8,9,13,3,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step325460 : Forces 13 101 13 [1,6,0,11,0,10,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step392037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392038⟩, True.intro⟩, step392039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231202 : Forces 13 101 12 [1,6,0,11,0,10,4,8,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325460
  decide +kernel

theorem step231203 : Forces 13 101 12 [1,6,0,0,11,10,4,8,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step231204 : Forces 13 101 12 [1,6,0,0,0,10,4,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151255 : Forces 13 101 11 [1,6,0,0,0,10,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step231200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231201⟩, step231202⟩, step231203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151256 : Forces 13 101 11 [1,6,0,0,0,0,4,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step88749 : Forces 13 101 10 [1,6,0,0,0,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step151251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151252⟩, step151253⟩, step151254⟩, step151255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88750 : Forces 13 101 10 [1,6,0,0,0,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42790 : Forces 13 101 9 [1,6,0,0,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88745⟩, step88746⟩, step88747⟩, step88748⟩, True.intro⟩, True.intro⟩, step88749⟩, step88750⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
