import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step151203 : Forces 13 101 11 [1,6,0,9,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step231050 : Forces 13 101 12 [1,6,10,9,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step231051 : Forces 13 101 12 [1,6,10,9,11,8,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step391822 : Forces 13 101 14 [1,6,10,9,0,8,4,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391823 : Forces 13 101 14 [1,6,10,9,13,8,4,11,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step426939 : Forces 13 101 15 [1,6,10,9,0,8,4,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426940 : Forces 13 101 15 [1,6,10,9,14,8,4,11,13,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step426941 : Forces 13 101 15 [1,6,10,9,0,8,4,11,13,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step391824 : Forces 13 101 14 [1,6,10,9,0,8,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step426939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391825 : Forces 13 101 14 [1,6,10,9,0,8,4,11,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325401 : Forces 13 101 13 [1,6,10,9,0,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step391822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391824⟩, step391825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231052 : Forces 13 101 12 [1,6,10,9,0,8,4,11,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325401
  decide +kernel

theorem step391826 : Forces 13 101 14 [1,6,10,9,0,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391827 : Forces 13 101 14 [1,6,10,9,13,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step391828 : Forces 13 101 14 [1,6,10,9,0,8,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step391829 : Forces 13 101 14 [1,6,10,9,0,8,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325402 : Forces 13 101 13 [1,6,10,9,0,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391827⟩, True.intro⟩, True.intro⟩, step391828⟩, True.intro⟩, step391829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231053 : Forces 13 101 12 [1,6,10,9,0,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325402
  decide +kernel

theorem step231054 : Forces 13 101 12 [1,6,10,9,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151204 : Forces 13 101 11 [1,6,10,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231051⟩, True.intro⟩, True.intro⟩, step231052⟩, step231053⟩, step231054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231055 : Forces 13 101 12 [1,6,0,9,10,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231056 : Forces 13 101 12 [1,6,11,9,10,8,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step391830 : Forces 13 101 14 [1,6,0,9,10,8,4,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391831 : Forces 13 101 14 [1,6,13,9,10,8,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426942 : Forces 13 101 15 [1,6,0,9,10,8,4,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426943 : Forces 13 101 15 [1,6,14,9,10,8,4,11,13,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step426944 : Forces 13 101 15 [1,6,0,9,10,8,4,11,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391832 : Forces 13 101 14 [1,6,0,9,10,8,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step426942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391833 : Forces 13 101 14 [1,6,0,9,10,8,4,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325403 : Forces 13 101 13 [1,6,0,9,10,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step391830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391832⟩, step391833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231057 : Forces 13 101 12 [1,6,0,9,10,8,4,11,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325403
  decide +kernel

theorem step391834 : Forces 13 101 14 [1,6,0,9,10,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391835 : Forces 13 101 14 [1,6,13,9,10,8,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426945 : Forces 13 101 15 [1,6,0,9,10,8,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442474 : Forces 13 101 16 [1,6,14,9,10,8,4,13,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step442475 : Forces 13 101 16 [1,6,14,9,10,8,4,13,11,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step426946 : Forces 13 101 15 [1,6,14,9,10,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step442474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426947 : Forces 13 101 15 [1,6,0,9,10,8,4,13,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391836 : Forces 13 101 14 [1,6,0,9,10,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step426945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391837 : Forces 13 101 14 [1,6,0,9,10,8,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325404 : Forces 13 101 13 [1,6,0,9,10,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391836⟩, True.intro⟩, step391837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231058 : Forces 13 101 12 [1,6,0,9,10,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325404
  decide +kernel

theorem step391838 : Forces 13 101 14 [1,6,0,9,10,8,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step391839 : Forces 13 101 14 [1,6,13,9,10,8,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step391840 : Forces 13 101 14 [1,6,0,9,10,8,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step391841 : Forces 13 101 14 [1,6,0,9,10,8,4,0,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step325405 : Forces 13 101 13 [1,6,0,9,10,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step391838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391840⟩, step391841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231059 : Forces 13 101 12 [1,6,0,9,10,8,4,0,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step325405
  decide +kernel

theorem step151205 : Forces 13 101 11 [1,6,0,9,10,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231057⟩, step231058⟩, step231059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231060 : Forces 13 101 12 [1,6,0,9,0,8,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step391842 : Forces 13 101 14 [1,6,11,9,0,8,4,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391843 : Forces 13 101 14 [1,6,11,9,13,8,4,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step391844 : Forces 13 101 14 [1,6,11,9,0,8,4,10,13,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step391845 : Forces 13 101 14 [1,6,11,9,0,8,4,10,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325406 : Forces 13 101 13 [1,6,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step391842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391844⟩, step391845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231061 : Forces 13 101 12 [1,6,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325406
  decide +kernel

theorem step391846 : Forces 13 101 14 [1,6,0,9,11,8,4,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391847 : Forces 13 101 14 [1,6,13,9,11,8,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step391848 : Forces 13 101 14 [1,6,0,9,11,8,4,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step442476 : Forces 13 101 16 [1,6,0,9,11,8,4,10,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442477 : Forces 13 101 16 [1,6,15,9,11,8,4,10,0,13,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step442478 : Forces 13 101 16 [1,6,0,9,11,8,4,10,15,13,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step426948 : Forces 13 101 15 [1,6,0,9,11,8,4,10,0,13,3,2] [] Required := by
  refine splitGap ?_ step442476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391849 : Forces 13 101 14 [1,6,0,9,11,8,4,10,0,13,3,2] [] Required := by
  refine advance 6 8 ?_ step426948
  decide +kernel

theorem step325407 : Forces 13 101 13 [1,6,0,9,11,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step391846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391848⟩, step391849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231062 : Forces 13 101 12 [1,6,0,9,11,8,4,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325407
  decide +kernel

theorem step391850 : Forces 13 101 14 [1,6,0,9,0,8,4,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391851 : Forces 13 101 14 [1,6,13,9,0,8,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step391852 : Forces 13 101 14 [1,6,0,9,13,8,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step442479 : Forces 13 101 16 [1,6,0,9,0,8,4,10,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442480 : Forces 13 101 16 [1,6,15,9,0,8,4,10,11,13,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442481 : Forces 13 101 16 [1,6,0,9,15,8,4,10,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step426949 : Forces 13 101 15 [1,6,0,9,0,8,4,10,11,13,3,2] [] Required := by
  refine splitGap ?_ step442479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442480⟩, True.intro⟩, step442481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391853 : Forces 13 101 14 [1,6,0,9,0,8,4,10,11,13,3,2] [] Required := by
  refine advance 6 8 ?_ step426949
  decide +kernel

theorem step325408 : Forces 13 101 13 [1,6,0,9,0,8,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step391850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391851⟩, True.intro⟩, step391852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231063 : Forces 13 101 12 [1,6,0,9,0,8,4,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325408
  decide +kernel

theorem step231064 : Forces 13 101 12 [1,6,0,9,0,8,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151206 : Forces 13 101 11 [1,6,0,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231061⟩, True.intro⟩, step231062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231063⟩, step231064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231065 : Forces 13 101 12 [1,6,0,9,0,8,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391854 : Forces 13 101 14 [1,6,11,9,0,8,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426950 : Forces 13 101 15 [1,6,11,9,13,8,4,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426951 : Forces 13 101 15 [1,6,11,9,13,8,4,14,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step426952 : Forces 13 101 15 [1,6,11,9,13,8,4,0,10,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391855 : Forces 13 101 14 [1,6,11,9,13,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426951⟩, True.intro⟩, step426952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391856 : Forces 13 101 14 [1,6,11,9,0,8,4,13,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step391857 : Forces 13 101 14 [1,6,11,9,0,8,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325409 : Forces 13 101 13 [1,6,11,9,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step391854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391855⟩, True.intro⟩, True.intro⟩, step391856⟩, True.intro⟩, step391857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231066 : Forces 13 101 12 [1,6,11,9,0,8,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325409
  decide +kernel

theorem step391858 : Forces 13 101 14 [1,6,0,9,11,8,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391859 : Forces 13 101 14 [1,6,13,9,11,8,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step391860 : Forces 13 101 14 [1,6,0,9,11,8,4,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391861 : Forces 13 101 14 [1,6,0,9,11,8,4,0,10,13,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step325410 : Forces 13 101 13 [1,6,0,9,11,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step391858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391860⟩, True.intro⟩, step391861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231067 : Forces 13 101 12 [1,6,0,9,11,8,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325410
  decide +kernel

theorem step391862 : Forces 13 101 14 [1,6,0,9,0,8,4,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step426953 : Forces 13 101 15 [1,6,13,9,0,8,4,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426954 : Forces 13 101 15 [1,6,13,9,14,8,4,11,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step426955 : Forces 13 101 15 [1,6,13,9,0,8,4,11,10,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391863 : Forces 13 101 14 [1,6,13,9,0,8,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391864 : Forces 13 101 14 [1,6,0,9,13,8,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step391865 : Forces 13 101 14 [1,6,0,9,0,8,4,11,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step325411 : Forces 13 101 13 [1,6,0,9,0,8,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step391862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391863⟩, True.intro⟩, step391864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231068 : Forces 13 101 12 [1,6,0,9,0,8,4,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325411
  decide +kernel

theorem step391866 : Forces 13 101 14 [1,6,0,9,0,8,4,0,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step442482 : Forces 13 101 16 [1,6,13,9,0,8,4,0,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step442483 : Forces 13 101 16 [1,6,13,9,15,8,4,0,10,11,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step442484 : Forces 13 101 16 [1,6,13,9,0,8,4,15,10,11,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426956 : Forces 13 101 15 [1,6,13,9,0,8,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step442482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442483⟩, True.intro⟩, True.intro⟩, step442484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391867 : Forces 13 101 14 [1,6,13,9,0,8,4,0,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426956
  decide +kernel

theorem step391868 : Forces 13 101 14 [1,6,0,9,13,8,4,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step442485 : Forces 13 101 16 [1,6,0,9,0,8,4,13,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442486 : Forces 13 101 16 [1,6,15,9,0,8,4,13,10,11,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step442487 : Forces 13 101 16 [1,6,0,9,15,8,4,13,10,11,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step426957 : Forces 13 101 15 [1,6,0,9,0,8,4,13,10,11,3,2] [] Required := by
  refine splitGap ?_ step442485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442486⟩, True.intro⟩, step442487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391869 : Forces 13 101 14 [1,6,0,9,0,8,4,13,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426957
  decide +kernel

theorem step325412 : Forces 13 101 13 [1,6,0,9,0,8,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step391866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391867⟩, True.intro⟩, step391868⟩, True.intro⟩, True.intro⟩, step391869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231069 : Forces 13 101 12 [1,6,0,9,0,8,4,0,10,11,3,2] [] Required := by
  refine advance 5 7 ?_ step325412
  decide +kernel

theorem step151207 : Forces 13 101 11 [1,6,0,9,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231066⟩, True.intro⟩, step231067⟩, True.intro⟩, True.intro⟩, step231068⟩, True.intro⟩, step231069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151208 : Forces 13 101 11 [1,6,0,9,0,8,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step88739 : Forces 13 101 10 [1,6,0,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151204⟩, True.intro⟩, step151205⟩, True.intro⟩, True.intro⟩, step151206⟩, step151207⟩, step151208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151209 : Forces 13 101 11 [1,6,0,0,9,8,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step151210 : Forces 13 101 11 [1,6,10,0,9,8,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step231070 : Forces 13 101 12 [1,6,0,10,9,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231071 : Forces 13 101 12 [1,6,11,10,9,8,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step391870 : Forces 13 101 14 [1,6,0,10,9,8,4,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391871 : Forces 13 101 14 [1,6,13,10,9,8,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step426958 : Forces 13 101 15 [1,6,0,10,9,8,4,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426959 : Forces 13 101 15 [1,6,14,10,9,8,4,11,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step426960 : Forces 13 101 15 [1,6,0,10,9,8,4,11,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391872 : Forces 13 101 14 [1,6,0,10,9,8,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step426958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391873 : Forces 13 101 14 [1,6,0,10,9,8,4,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step325413 : Forces 13 101 13 [1,6,0,10,9,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step391870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391872⟩, step391873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231072 : Forces 13 101 12 [1,6,0,10,9,8,4,11,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325413
  decide +kernel

theorem step391874 : Forces 13 101 14 [1,6,0,10,9,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391875 : Forces 13 101 14 [1,6,13,10,9,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391876 : Forces 13 101 14 [1,6,0,10,9,8,4,13,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391877 : Forces 13 101 14 [1,6,0,10,9,8,4,0,11,13,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step325414 : Forces 13 101 13 [1,6,0,10,9,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391876⟩, True.intro⟩, step391877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231073 : Forces 13 101 12 [1,6,0,10,9,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325414
  decide +kernel

theorem step391878 : Forces 13 101 14 [1,6,0,10,9,8,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step391879 : Forces 13 101 14 [1,6,13,10,9,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391880 : Forces 13 101 14 [1,6,0,10,9,8,4,13,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391881 : Forces 13 101 14 [1,6,0,10,9,8,4,0,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step325415 : Forces 13 101 13 [1,6,0,10,9,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step391878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391880⟩, step391881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231074 : Forces 13 101 12 [1,6,0,10,9,8,4,0,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step325415
  decide +kernel

theorem step151211 : Forces 13 101 11 [1,6,0,10,9,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231072⟩, step231073⟩, step231074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231075 : Forces 13 101 12 [1,6,0,0,9,8,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231076 : Forces 13 101 12 [1,6,11,0,9,8,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step391882 : Forces 13 101 14 [1,6,0,11,9,8,4,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391883 : Forces 13 101 14 [1,6,13,11,9,8,4,10,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step442488 : Forces 13 101 16 [1,6,0,11,9,8,4,10,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442489 : Forces 13 101 16 [1,6,15,11,9,8,4,10,13,0,3,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step442490 : Forces 13 101 16 [1,6,0,11,9,8,4,10,13,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426961 : Forces 13 101 15 [1,6,0,11,9,8,4,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step442488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391884 : Forces 13 101 14 [1,6,0,11,9,8,4,10,13,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426961
  decide +kernel

theorem step391885 : Forces 13 101 14 [1,6,0,11,9,8,4,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step325416 : Forces 13 101 13 [1,6,0,11,9,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step391882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391884⟩, step391885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231077 : Forces 13 101 12 [1,6,0,11,9,8,4,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325416
  decide +kernel

theorem step231078 : Forces 13 101 12 [1,6,0,0,9,8,4,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step231079 : Forces 13 101 12 [1,6,0,0,9,8,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151212 : Forces 13 101 11 [1,6,0,0,9,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231076⟩, step231077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231078⟩, step231079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231080 : Forces 13 101 12 [1,6,0,0,9,8,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step231081 : Forces 13 101 12 [1,6,11,0,9,8,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step391886 : Forces 13 101 14 [1,6,0,11,9,8,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391887 : Forces 13 101 14 [1,6,13,11,9,8,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step391888 : Forces 13 101 14 [1,6,0,11,9,8,4,13,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391889 : Forces 13 101 14 [1,6,0,11,9,8,4,0,10,13,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step325417 : Forces 13 101 13 [1,6,0,11,9,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step391886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391888⟩, True.intro⟩, step391889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231082 : Forces 13 101 12 [1,6,0,11,9,8,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325417
  decide +kernel

theorem step231083 : Forces 13 101 12 [1,6,0,0,9,8,4,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step231084 : Forces 13 101 12 [1,6,0,0,9,8,4,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step151213 : Forces 13 101 11 [1,6,0,0,9,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231081⟩, step231082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231083⟩, True.intro⟩, step231084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151214 : Forces 13 101 11 [1,6,0,0,9,8,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step88740 : Forces 13 101 10 [1,6,0,0,9,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151210⟩, step151211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151212⟩, step151213⟩, step151214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151215 : Forces 13 101 11 [1,6,0,0,0,8,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step151216 : Forces 13 101 11 [1,6,10,0,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step231085 : Forces 13 101 12 [1,6,0,10,0,8,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step231086 : Forces 13 101 12 [1,6,11,10,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step231087 : Forces 13 101 12 [1,6,0,10,11,8,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step426962 : Forces 13 101 15 [1,6,0,10,0,8,4,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step426963 : Forces 13 101 15 [1,6,14,10,0,8,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426964 : Forces 13 101 15 [1,6,0,10,14,8,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step442491 : Forces 13 101 16 [1,6,0,10,0,8,4,9,11,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442492 : Forces 13 101 16 [1,6,15,10,0,8,4,9,11,14,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step442493 : Forces 13 101 16 [1,6,0,10,15,8,4,9,11,14,3,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step426965 : Forces 13 101 15 [1,6,0,10,0,8,4,9,11,14,3,2] [] Required := by
  refine splitGap ?_ step442491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442492⟩, True.intro⟩, step442493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391890 : Forces 13 101 14 [1,6,0,10,0,8,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426963⟩, True.intro⟩, step426964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325418 : Forces 13 101 13 [1,6,0,10,0,8,4,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391890
  decide +kernel

theorem step231088 : Forces 13 101 12 [1,6,0,10,0,8,4,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325418
  decide +kernel

theorem step231089 : Forces 13 101 12 [1,6,0,10,0,8,4,9,0,11,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step151217 : Forces 13 101 11 [1,6,0,10,0,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231086⟩, True.intro⟩, step231087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231088⟩, step231089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231090 : Forces 13 101 12 [1,6,0,0,10,8,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step231091 : Forces 13 101 12 [1,6,11,0,10,8,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step231092 : Forces 13 101 12 [1,6,0,11,10,8,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step426966 : Forces 13 101 15 [1,6,0,0,10,8,4,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426967 : Forces 13 101 15 [1,6,14,0,10,8,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426968 : Forces 13 101 15 [1,6,0,14,10,8,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step426969 : Forces 13 101 15 [1,6,0,0,10,8,4,9,11,14,3,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step391891 : Forces 13 101 14 [1,6,0,0,10,8,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426967⟩, step426968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325419 : Forces 13 101 13 [1,6,0,0,10,8,4,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391891
  decide +kernel

theorem step231093 : Forces 13 101 12 [1,6,0,0,10,8,4,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325419
  decide +kernel

theorem step231094 : Forces 13 101 12 [1,6,0,0,10,8,4,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step151218 : Forces 13 101 11 [1,6,0,0,10,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231091⟩, step231092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231093⟩, step231094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231095 : Forces 13 101 12 [1,6,0,0,0,8,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step426970 : Forces 13 101 15 [1,6,11,0,0,8,4,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step426971 : Forces 13 101 15 [1,6,11,14,0,8,4,9,10,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step426972 : Forces 13 101 15 [1,6,11,0,14,8,4,9,10,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xc5282108)] ?_
  decide +kernel

theorem step426973 : Forces 13 101 15 [1,6,11,0,0,8,4,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391892 : Forces 13 101 14 [1,6,11,0,0,8,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426971⟩, step426972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325420 : Forces 13 101 13 [1,6,11,0,0,8,4,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391892
  decide +kernel

theorem step231096 : Forces 13 101 12 [1,6,11,0,0,8,4,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325420
  decide +kernel

theorem step426974 : Forces 13 101 15 [1,6,0,11,0,8,4,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step426975 : Forces 13 101 15 [1,6,14,11,0,8,4,9,10,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step442494 : Forces 13 101 16 [1,6,0,11,14,8,4,9,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442495 : Forces 13 101 16 [1,6,15,11,14,8,4,9,10,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442496 : Forces 13 101 16 [1,6,0,11,14,8,4,9,10,15,3,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step426976 : Forces 13 101 15 [1,6,0,11,14,8,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step442494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426977 : Forces 13 101 15 [1,6,0,11,0,8,4,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391893 : Forces 13 101 14 [1,6,0,11,0,8,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426975⟩, True.intro⟩, step426976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325421 : Forces 13 101 13 [1,6,0,11,0,8,4,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391893
  decide +kernel

theorem step231097 : Forces 13 101 12 [1,6,0,11,0,8,4,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325421
  decide +kernel

theorem step231098 : Forces 13 101 12 [1,6,0,0,11,8,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231099 : Forces 13 101 12 [1,6,0,0,0,8,4,9,10,11,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step151219 : Forces 13 101 11 [1,6,0,0,0,8,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step231095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231096⟩, step231097⟩, step231098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151220 : Forces 13 101 11 [1,6,0,0,0,8,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88741 : Forces 13 101 10 [1,6,0,0,0,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151216⟩, step151217⟩, step151218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151219⟩, step151220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151221 : Forces 13 101 11 [1,6,0,0,0,8,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step231100 : Forces 13 101 12 [1,6,10,0,0,8,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391894 : Forces 13 101 14 [1,6,10,11,0,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391895 : Forces 13 101 14 [1,6,10,11,13,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step391896 : Forces 13 101 14 [1,6,10,11,0,8,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step391897 : Forces 13 101 14 [1,6,10,11,0,8,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325422 : Forces 13 101 13 [1,6,10,11,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391895⟩, True.intro⟩, True.intro⟩, step391896⟩, True.intro⟩, step391897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231101 : Forces 13 101 12 [1,6,10,11,0,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325422
  decide +kernel

theorem step391898 : Forces 13 101 14 [1,6,10,0,11,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391899 : Forces 13 101 14 [1,6,10,13,11,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391900 : Forces 13 101 14 [1,6,10,0,11,8,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step391901 : Forces 13 101 14 [1,6,10,0,11,8,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325423 : Forces 13 101 13 [1,6,10,0,11,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391900⟩, True.intro⟩, step391901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231102 : Forces 13 101 12 [1,6,10,0,11,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325423
  decide +kernel

theorem step391902 : Forces 13 101 14 [1,6,10,0,0,8,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step391903 : Forces 13 101 14 [1,6,10,13,0,8,4,11,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step426978 : Forces 13 101 15 [1,6,10,0,13,8,4,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426979 : Forces 13 101 15 [1,6,10,14,13,8,4,11,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step426980 : Forces 13 101 15 [1,6,10,0,13,8,4,11,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step391904 : Forces 13 101 14 [1,6,10,0,13,8,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step426978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391905 : Forces 13 101 14 [1,6,10,0,0,8,4,11,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325424 : Forces 13 101 13 [1,6,10,0,0,8,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391903⟩, step391904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231103 : Forces 13 101 12 [1,6,10,0,0,8,4,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325424
  decide +kernel

theorem step231104 : Forces 13 101 12 [1,6,10,0,0,8,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151222 : Forces 13 101 11 [1,6,10,0,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231101⟩, step231102⟩, True.intro⟩, True.intro⟩, step231103⟩, True.intro⟩, step231104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231105 : Forces 13 101 12 [1,6,0,10,0,8,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391906 : Forces 13 101 14 [1,6,11,10,0,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391907 : Forces 13 101 14 [1,6,11,10,13,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step391908 : Forces 13 101 14 [1,6,11,10,0,8,4,13,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step391909 : Forces 13 101 14 [1,6,11,10,0,8,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325425 : Forces 13 101 13 [1,6,11,10,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391907⟩, True.intro⟩, True.intro⟩, step391908⟩, True.intro⟩, step391909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231106 : Forces 13 101 12 [1,6,11,10,0,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325425
  decide +kernel

theorem step391910 : Forces 13 101 14 [1,6,0,10,11,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391911 : Forces 13 101 14 [1,6,13,10,11,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step426981 : Forces 13 101 15 [1,6,0,10,11,8,4,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426982 : Forces 13 101 15 [1,6,14,10,11,8,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step426983 : Forces 13 101 15 [1,6,0,10,11,8,4,13,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step391912 : Forces 13 101 14 [1,6,0,10,11,8,4,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step426981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426984 : Forces 13 101 15 [1,6,0,10,11,8,4,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step426985 : Forces 13 101 15 [1,6,14,10,11,8,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step426986 : Forces 13 101 15 [1,6,0,10,11,8,4,14,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step391913 : Forces 13 101 14 [1,6,0,10,11,8,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step426984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325426 : Forces 13 101 13 [1,6,0,10,11,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391912⟩, True.intro⟩, step391913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231107 : Forces 13 101 12 [1,6,0,10,11,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325426
  decide +kernel

theorem step391914 : Forces 13 101 14 [1,6,0,10,0,8,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391915 : Forces 13 101 14 [1,6,13,10,0,8,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391916 : Forces 13 101 14 [1,6,0,10,13,8,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step426987 : Forces 13 101 15 [1,6,0,10,0,8,4,11,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426988 : Forces 13 101 15 [1,6,14,10,0,8,4,11,9,13,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426989 : Forces 13 101 15 [1,6,0,10,14,8,4,11,9,13,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step391917 : Forces 13 101 14 [1,6,0,10,0,8,4,11,9,13,3,2] [] Required := by
  refine splitGap ?_ step426987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426988⟩, True.intro⟩, step426989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325427 : Forces 13 101 13 [1,6,0,10,0,8,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391915⟩, True.intro⟩, step391916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231108 : Forces 13 101 12 [1,6,0,10,0,8,4,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325427
  decide +kernel

theorem step391918 : Forces 13 101 14 [1,6,0,10,0,8,4,0,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391919 : Forces 13 101 14 [1,6,13,10,0,8,4,0,9,11,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step391920 : Forces 13 101 14 [1,6,0,10,13,8,4,0,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step391921 : Forces 13 101 14 [1,6,0,10,0,8,4,13,9,11,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step325428 : Forces 13 101 13 [1,6,0,10,0,8,4,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step391918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391919⟩, True.intro⟩, step391920⟩, True.intro⟩, True.intro⟩, step391921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231109 : Forces 13 101 12 [1,6,0,10,0,8,4,0,9,11,3,2] [] Required := by
  refine advance 5 7 ?_ step325428
  decide +kernel

theorem step151223 : Forces 13 101 11 [1,6,0,10,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231106⟩, True.intro⟩, step231107⟩, True.intro⟩, True.intro⟩, step231108⟩, True.intro⟩, step231109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231110 : Forces 13 101 12 [1,6,0,0,10,8,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step231111 : Forces 13 101 12 [1,6,11,0,10,8,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step391922 : Forces 13 101 14 [1,6,0,11,10,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426990 : Forces 13 101 15 [1,6,13,11,10,8,4,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426991 : Forces 13 101 15 [1,6,13,11,10,8,4,14,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426992 : Forces 13 101 15 [1,6,13,11,10,8,4,0,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391923 : Forces 13 101 14 [1,6,13,11,10,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426991⟩, True.intro⟩, step426992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391924 : Forces 13 101 14 [1,6,0,11,10,8,4,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step391925 : Forces 13 101 14 [1,6,0,11,10,8,4,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325429 : Forces 13 101 13 [1,6,0,11,10,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391924⟩, True.intro⟩, step391925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231112 : Forces 13 101 12 [1,6,0,11,10,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325429
  decide +kernel

theorem step391926 : Forces 13 101 14 [1,6,0,0,10,8,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391927 : Forces 13 101 14 [1,6,13,0,10,8,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391928 : Forces 13 101 14 [1,6,0,13,10,8,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391929 : Forces 13 101 14 [1,6,0,0,10,8,4,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325430 : Forces 13 101 13 [1,6,0,0,10,8,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391927⟩, step391928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231113 : Forces 13 101 12 [1,6,0,0,10,8,4,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325430
  decide +kernel

theorem step231114 : Forces 13 101 12 [1,6,0,0,10,8,4,0,9,11,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step151224 : Forces 13 101 11 [1,6,0,0,10,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231111⟩, step231112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231113⟩, True.intro⟩, step231114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231115 : Forces 13 101 12 [1,6,0,0,0,8,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step391930 : Forces 13 101 14 [1,6,11,0,0,8,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step391931 : Forces 13 101 14 [1,6,11,13,0,8,4,10,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step442497 : Forces 13 101 16 [1,6,11,0,13,8,4,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448696 : Forces 13 101 17 [1,6,11,15,13,8,4,10,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step448697 : Forces 13 101 17 [1,6,11,15,13,8,4,10,9,16,3,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step442498 : Forces 13 101 16 [1,6,11,15,13,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step448696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442499 : Forces 13 101 16 [1,6,11,0,13,8,4,10,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426993 : Forces 13 101 15 [1,6,11,0,13,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step442497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391932 : Forces 13 101 14 [1,6,11,0,13,8,4,10,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426993
  decide +kernel

theorem step391933 : Forces 13 101 14 [1,6,11,0,0,8,4,10,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325431 : Forces 13 101 13 [1,6,11,0,0,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step391930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391931⟩, step391932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231116 : Forces 13 101 12 [1,6,11,0,0,8,4,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325431
  decide +kernel

theorem step391934 : Forces 13 101 14 [1,6,0,11,0,8,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391935 : Forces 13 101 14 [1,6,13,11,0,8,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step442500 : Forces 13 101 16 [1,6,0,11,13,8,4,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442501 : Forces 13 101 16 [1,6,15,11,13,8,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step442502 : Forces 13 101 16 [1,6,0,11,13,8,4,10,9,15,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step426994 : Forces 13 101 15 [1,6,0,11,13,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step442500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391936 : Forces 13 101 14 [1,6,0,11,13,8,4,10,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426994
  decide +kernel

theorem step391937 : Forces 13 101 14 [1,6,0,11,0,8,4,10,9,13,3,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step325432 : Forces 13 101 13 [1,6,0,11,0,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step391934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391935⟩, True.intro⟩, step391936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231117 : Forces 13 101 12 [1,6,0,11,0,8,4,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325432
  decide +kernel

theorem step231118 : Forces 13 101 12 [1,6,0,0,11,8,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231119 : Forces 13 101 12 [1,6,0,0,0,8,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151225 : Forces 13 101 11 [1,6,0,0,0,8,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step231115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231116⟩, step231117⟩, step231118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151226 : Forces 13 101 11 [1,6,0,0,0,8,4,0,9,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step88742 : Forces 13 101 10 [1,6,0,0,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151222⟩, step151223⟩, step151224⟩, True.intro⟩, True.intro⟩, step151225⟩, True.intro⟩, step151226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88743 : Forces 13 101 10 [1,6,0,0,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

end Pure13L101
