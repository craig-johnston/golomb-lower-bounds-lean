import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66668 : Forces 13 101 10 [1,7,0,0,0,0,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step194910 : Forces 13 101 12 [1,7,9,0,0,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step283690 : Forces 13 101 13 [1,7,9,11,0,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step365946 : Forces 13 101 14 [1,7,9,11,12,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365947 : Forces 13 101 14 [1,7,9,11,12,13,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step365948 : Forces 13 101 14 [1,7,9,11,12,0,6,4,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step365949 : Forces 13 101 14 [1,7,9,11,12,0,6,4,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step283691 : Forces 13 101 13 [1,7,9,11,12,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365947⟩, True.intro⟩, True.intro⟩, step365948⟩, step365949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283692 : Forces 13 101 13 [1,7,9,11,0,12,6,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step283693 : Forces 13 101 13 [1,7,9,11,0,0,6,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283694 : Forces 13 101 13 [1,7,9,11,0,0,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194911 : Forces 13 101 12 [1,7,9,11,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283691⟩, step283692⟩, True.intro⟩, True.intro⟩, step283693⟩, step283694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283695 : Forces 13 101 13 [1,7,9,0,11,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365950 : Forces 13 101 14 [1,7,9,12,11,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365951 : Forces 13 101 14 [1,7,9,12,11,13,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step365952 : Forces 13 101 14 [1,7,9,12,11,0,6,4,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step365953 : Forces 13 101 14 [1,7,9,12,11,0,6,4,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step283696 : Forces 13 101 13 [1,7,9,12,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365951⟩, True.intro⟩, True.intro⟩, step365952⟩, step365953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283697 : Forces 13 101 13 [1,7,9,0,11,12,6,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step283698 : Forces 13 101 13 [1,7,9,0,11,0,6,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283699 : Forces 13 101 13 [1,7,9,0,11,0,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194912 : Forces 13 101 12 [1,7,9,0,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283696⟩, True.intro⟩, step283697⟩, True.intro⟩, True.intro⟩, step283698⟩, step283699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194913 : Forces 13 101 12 [1,7,9,0,0,11,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step283700 : Forces 13 101 13 [1,7,9,0,0,0,6,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step283701 : Forces 13 101 13 [1,7,9,12,0,0,6,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step365954 : Forces 13 101 14 [1,7,9,0,12,0,6,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412694 : Forces 13 101 15 [1,7,9,13,12,0,6,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450593 : Forces 13 101 19 [1,7,9,13,12,14,6,4,11,0,2,3] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450594 : Forces 13 101 19 [1,7,9,13,12,14,6,4,11,18,2,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step449594 : Forces 13 101 18 [1,7,9,13,12,14,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step450593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445808 : Forces 13 101 17 [1,7,9,13,12,14,6,4,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step449594
  decide +kernel

theorem step436069 : Forces 13 101 16 [1,7,9,13,12,14,6,4,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step445808
  decide +kernel

theorem step412695 : Forces 13 101 15 [1,7,9,13,12,14,6,4,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step436069
  decide +kernel

theorem step412696 : Forces 13 101 15 [1,7,9,13,12,0,6,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365955 : Forces 13 101 14 [1,7,9,13,12,0,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412697 : Forces 13 101 15 [1,7,9,0,12,13,6,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412698 : Forces 13 101 15 [1,7,9,14,12,13,6,4,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step412699 : Forces 13 101 15 [1,7,9,0,12,13,6,4,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365956 : Forces 13 101 14 [1,7,9,0,12,13,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365957 : Forces 13 101 14 [1,7,9,0,12,0,6,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step283702 : Forces 13 101 13 [1,7,9,0,12,0,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365955⟩, True.intro⟩, step365956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283703 : Forces 13 101 13 [1,7,9,0,0,12,6,4,11,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step283704 : Forces 13 101 13 [1,7,9,0,0,0,6,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194914 : Forces 13 101 12 [1,7,9,0,0,0,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283701⟩, step283702⟩, step283703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194915 : Forces 13 101 12 [1,7,9,0,0,0,6,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122081 : Forces 13 101 11 [1,7,9,0,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194911⟩, step194912⟩, step194913⟩, True.intro⟩, True.intro⟩, step194914⟩, step194915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66669 : Forces 13 101 10 [1,7,9,0,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122081
  decide +kernel

theorem step194916 : Forces 13 101 12 [1,7,0,9,0,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step283705 : Forces 13 101 13 [1,7,11,9,0,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step365958 : Forces 13 101 14 [1,7,11,9,12,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365959 : Forces 13 101 14 [1,7,11,9,12,13,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412700 : Forces 13 101 15 [1,7,11,9,12,0,6,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412701 : Forces 13 101 15 [1,7,11,9,12,14,6,4,13,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step412702 : Forces 13 101 15 [1,7,11,9,12,0,6,4,13,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365960 : Forces 13 101 14 [1,7,11,9,12,0,6,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365961 : Forces 13 101 14 [1,7,11,9,12,0,6,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283706 : Forces 13 101 13 [1,7,11,9,12,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365959⟩, True.intro⟩, True.intro⟩, step365960⟩, step365961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283707 : Forces 13 101 13 [1,7,11,9,0,12,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365962 : Forces 13 101 14 [1,7,11,9,0,0,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step365963 : Forces 13 101 14 [1,7,11,9,13,0,6,4,12,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365964 : Forces 13 101 14 [1,7,11,9,0,13,6,4,12,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365965 : Forces 13 101 14 [1,7,11,9,0,0,6,4,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283708 : Forces 13 101 13 [1,7,11,9,0,0,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365963⟩, step365964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283709 : Forces 13 101 13 [1,7,11,9,0,0,6,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step194917 : Forces 13 101 12 [1,7,11,9,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283706⟩, step283707⟩, True.intro⟩, True.intro⟩, step283708⟩, step283709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283710 : Forces 13 101 13 [1,7,0,9,11,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283711 : Forces 13 101 13 [1,7,12,9,11,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365966 : Forces 13 101 14 [1,7,0,9,11,12,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365967 : Forces 13 101 14 [1,7,13,9,11,12,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step365968 : Forces 13 101 14 [1,7,0,9,11,12,6,4,13,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365969 : Forces 13 101 14 [1,7,0,9,11,12,6,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step283712 : Forces 13 101 13 [1,7,0,9,11,12,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365968⟩, step365969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365970 : Forces 13 101 14 [1,7,0,9,11,0,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365971 : Forces 13 101 14 [1,7,13,9,11,0,6,4,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365972 : Forces 13 101 14 [1,7,0,9,11,13,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step365973 : Forces 13 101 14 [1,7,0,9,11,0,6,4,12,13,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step283713 : Forces 13 101 13 [1,7,0,9,11,0,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365971⟩, True.intro⟩, True.intro⟩, step365972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365974 : Forces 13 101 14 [1,7,0,9,11,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365975 : Forces 13 101 14 [1,7,13,9,11,0,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step436070 : Forces 13 101 16 [1,7,0,9,11,13,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436071 : Forces 13 101 16 [1,7,15,9,11,13,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step436072 : Forces 13 101 16 [1,7,0,9,11,13,6,4,15,12,2,3] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step412703 : Forces 13 101 15 [1,7,0,9,11,13,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365976 : Forces 13 101 14 [1,7,0,9,11,13,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412703
  decide +kernel

theorem step365977 : Forces 13 101 14 [1,7,0,9,11,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283714 : Forces 13 101 13 [1,7,0,9,11,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365975⟩, True.intro⟩, True.intro⟩, step365976⟩, True.intro⟩, True.intro⟩, step365977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194918 : Forces 13 101 12 [1,7,0,9,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283711⟩, True.intro⟩, True.intro⟩, step283712⟩, True.intro⟩, True.intro⟩, step283713⟩, step283714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283715 : Forces 13 101 13 [1,7,0,9,0,11,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283716 : Forces 13 101 13 [1,7,12,9,0,11,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step283717 : Forces 13 101 13 [1,7,0,9,12,11,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step365978 : Forces 13 101 14 [1,7,0,9,0,11,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365979 : Forces 13 101 14 [1,7,13,9,0,11,6,4,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365980 : Forces 13 101 14 [1,7,0,9,13,11,6,4,12,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365981 : Forces 13 101 14 [1,7,0,9,0,11,6,4,12,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step283718 : Forces 13 101 13 [1,7,0,9,0,11,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365979⟩, True.intro⟩, step365980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283719 : Forces 13 101 13 [1,7,0,9,0,11,6,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194919 : Forces 13 101 12 [1,7,0,9,0,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283716⟩, True.intro⟩, step283717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283718⟩, step283719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283720 : Forces 13 101 13 [1,7,0,9,0,0,6,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step283721 : Forces 13 101 13 [1,7,12,9,0,0,6,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step283722 : Forces 13 101 13 [1,7,0,9,12,0,6,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step365982 : Forces 13 101 14 [1,7,0,9,0,12,6,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365983 : Forces 13 101 14 [1,7,13,9,0,12,6,4,11,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step365984 : Forces 13 101 14 [1,7,0,9,13,12,6,4,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step365985 : Forces 13 101 14 [1,7,0,9,0,12,6,4,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step283723 : Forces 13 101 13 [1,7,0,9,0,12,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365983⟩, True.intro⟩, step365984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283724 : Forces 13 101 13 [1,7,0,9,0,0,6,4,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step194920 : Forces 13 101 12 [1,7,0,9,0,0,6,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283721⟩, True.intro⟩, step283722⟩, step283723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194921 : Forces 13 101 12 [1,7,0,9,0,0,6,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step122082 : Forces 13 101 11 [1,7,0,9,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194917⟩, True.intro⟩, step194918⟩, step194919⟩, True.intro⟩, True.intro⟩, step194920⟩, step194921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66670 : Forces 13 101 10 [1,7,0,9,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122082
  decide +kernel

theorem step194922 : Forces 13 101 12 [1,7,0,0,9,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step283725 : Forces 13 101 13 [1,7,11,0,9,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365986 : Forces 13 101 14 [1,7,11,12,9,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365987 : Forces 13 101 14 [1,7,11,12,9,13,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step365988 : Forces 13 101 14 [1,7,11,12,9,0,6,4,13,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step365989 : Forces 13 101 14 [1,7,11,12,9,0,6,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283726 : Forces 13 101 13 [1,7,11,12,9,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365987⟩, True.intro⟩, True.intro⟩, step365988⟩, step365989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283727 : Forces 13 101 13 [1,7,11,0,9,12,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365990 : Forces 13 101 14 [1,7,11,0,9,0,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365991 : Forces 13 101 14 [1,7,11,13,9,0,6,4,12,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365992 : Forces 13 101 14 [1,7,11,0,9,13,6,4,12,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365993 : Forces 13 101 14 [1,7,11,0,9,0,6,4,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283728 : Forces 13 101 13 [1,7,11,0,9,0,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365991⟩, True.intro⟩, step365992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365994 : Forces 13 101 14 [1,7,11,0,9,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step436073 : Forces 13 101 16 [1,7,11,13,9,0,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436074 : Forces 13 101 16 [1,7,11,13,9,15,6,4,0,12,2,3] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step436075 : Forces 13 101 16 [1,7,11,13,9,0,6,4,15,12,2,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step412704 : Forces 13 101 15 [1,7,11,13,9,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436074⟩, True.intro⟩, True.intro⟩, step436075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365995 : Forces 13 101 14 [1,7,11,13,9,0,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412704
  decide +kernel

theorem step365996 : Forces 13 101 14 [1,7,11,0,9,13,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365997 : Forces 13 101 14 [1,7,11,0,9,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283729 : Forces 13 101 13 [1,7,11,0,9,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365995⟩, True.intro⟩, step365996⟩, True.intro⟩, True.intro⟩, step365997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194923 : Forces 13 101 12 [1,7,11,0,9,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283726⟩, True.intro⟩, step283727⟩, True.intro⟩, True.intro⟩, step283728⟩, step283729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283730 : Forces 13 101 13 [1,7,0,11,9,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283731 : Forces 13 101 13 [1,7,12,11,9,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365998 : Forces 13 101 14 [1,7,0,11,9,12,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365999 : Forces 13 101 14 [1,7,13,11,9,12,6,4,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step366000 : Forces 13 101 14 [1,7,0,11,9,12,6,4,13,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step366001 : Forces 13 101 14 [1,7,0,11,9,12,6,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step283732 : Forces 13 101 13 [1,7,0,11,9,12,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366000⟩, step366001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283733 : Forces 13 101 13 [1,7,0,11,9,0,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step366002 : Forces 13 101 14 [1,7,0,11,9,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366003 : Forces 13 101 14 [1,7,13,11,9,0,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step436076 : Forces 13 101 16 [1,7,0,11,9,13,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436077 : Forces 13 101 16 [1,7,15,11,9,13,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step436078 : Forces 13 101 16 [1,7,0,11,9,13,6,4,15,12,2,3] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step412705 : Forces 13 101 15 [1,7,0,11,9,13,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366004 : Forces 13 101 14 [1,7,0,11,9,13,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412705
  decide +kernel

theorem step366005 : Forces 13 101 14 [1,7,0,11,9,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283734 : Forces 13 101 13 [1,7,0,11,9,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step366002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366003⟩, True.intro⟩, True.intro⟩, step366004⟩, True.intro⟩, True.intro⟩, step366005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194924 : Forces 13 101 12 [1,7,0,11,9,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283731⟩, True.intro⟩, True.intro⟩, step283732⟩, True.intro⟩, True.intro⟩, step283733⟩, step283734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283735 : Forces 13 101 13 [1,7,0,0,9,11,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step283736 : Forces 13 101 13 [1,7,12,0,9,11,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step283737 : Forces 13 101 13 [1,7,0,12,9,11,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step283738 : Forces 13 101 13 [1,7,0,0,9,11,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step283739 : Forces 13 101 13 [1,7,0,0,9,11,6,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194925 : Forces 13 101 12 [1,7,0,0,9,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283736⟩, step283737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283738⟩, step283739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194926 : Forces 13 101 12 [1,7,0,0,9,0,6,4,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step194927 : Forces 13 101 12 [1,7,0,0,9,0,6,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step122083 : Forces 13 101 11 [1,7,0,0,9,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194923⟩, step194924⟩, True.intro⟩, step194925⟩, True.intro⟩, True.intro⟩, step194926⟩, step194927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66671 : Forces 13 101 10 [1,7,0,0,9,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122083
  decide +kernel

theorem step194928 : Forces 13 101 12 [1,7,0,0,0,9,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step194929 : Forces 13 101 12 [1,7,11,0,0,9,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step283740 : Forces 13 101 13 [1,7,0,11,0,9,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283741 : Forces 13 101 13 [1,7,12,11,0,9,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step366006 : Forces 13 101 14 [1,7,0,11,12,9,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step366007 : Forces 13 101 14 [1,7,13,11,12,9,6,4,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step366008 : Forces 13 101 14 [1,7,0,11,12,9,6,4,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step366009 : Forces 13 101 14 [1,7,0,11,12,9,6,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step283742 : Forces 13 101 13 [1,7,0,11,12,9,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366008⟩, step366009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366010 : Forces 13 101 14 [1,7,0,11,0,9,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step366011 : Forces 13 101 14 [1,7,13,11,0,9,6,4,12,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step366012 : Forces 13 101 14 [1,7,0,11,13,9,6,4,12,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step366013 : Forces 13 101 14 [1,7,0,11,0,9,6,4,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step283743 : Forces 13 101 13 [1,7,0,11,0,9,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step366010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366011⟩, True.intro⟩, step366012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283744 : Forces 13 101 13 [1,7,0,11,0,9,6,4,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325281a29481c318818c2),(1,p 0x992940529418c6)] ?_
  decide +kernel

theorem step194930 : Forces 13 101 12 [1,7,0,11,0,9,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283741⟩, True.intro⟩, step283742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283743⟩, step283744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283745 : Forces 13 101 13 [1,7,0,0,11,9,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step283746 : Forces 13 101 13 [1,7,12,0,11,9,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step366014 : Forces 13 101 14 [1,7,0,12,11,9,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step366015 : Forces 13 101 14 [1,7,13,12,11,9,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step366016 : Forces 13 101 14 [1,7,0,12,11,9,6,4,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step366017 : Forces 13 101 14 [1,7,0,12,11,9,6,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step283747 : Forces 13 101 13 [1,7,0,12,11,9,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366016⟩, step366017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283748 : Forces 13 101 13 [1,7,0,0,11,9,6,4,12,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step283749 : Forces 13 101 13 [1,7,0,0,11,9,6,4,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x992940b1c318818c2),(1,p 0x1325281218c6)] ?_
  decide +kernel

theorem step194931 : Forces 13 101 12 [1,7,0,0,11,9,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283746⟩, step283747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283748⟩, step283749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194932 : Forces 13 101 12 [1,7,0,0,0,9,6,4,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step194933 : Forces 13 101 12 [1,7,0,0,0,9,6,4,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x94a469218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step122084 : Forces 13 101 11 [1,7,0,0,0,9,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194929⟩, step194930⟩, step194931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194932⟩, step194933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66672 : Forces 13 101 10 [1,7,0,0,0,9,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122084
  decide +kernel

theorem step66673 : Forces 13 101 10 [1,7,0,0,0,0,6,4,9,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x326292314818a39344d2c518828c2),(435,p 0x326292314816a39344d2c418820c2),(3043,p 0x1a59218c6)] ?_
  decide +kernel

theorem step66674 : Forces 13 101 10 [1,7,0,0,0,0,6,4,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0x19312818939344f2c418820c2),(277,p 0x12948f2c91c318818c2),(2223,p 0x25291e59218c6),(277,p 0x94a459218c6),(2778,p 0x59218c6)] ?_
  decide +kernel

theorem step31486 : Forces 13 101 9 [1,7,0,0,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66669⟩, step66670⟩, step66671⟩, step66672⟩, True.intro⟩, True.intro⟩, step66673⟩, step66674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14251 : Forces 13 101 8 [1,7,0,0,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31486
  decide +kernel

theorem step31487 : Forces 13 101 9 [1,0,7,0,0,0,6,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step194934 : Forces 13 101 12 [1,8,7,0,0,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step194935 : Forces 13 101 12 [1,8,7,11,0,0,6,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step283750 : Forces 13 101 13 [1,8,7,0,11,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step366018 : Forces 13 101 14 [1,8,7,12,11,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step366019 : Forces 13 101 14 [1,8,7,12,11,13,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step366020 : Forces 13 101 14 [1,8,7,12,11,0,6,4,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step366021 : Forces 13 101 14 [1,8,7,12,11,0,6,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283751 : Forces 13 101 13 [1,8,7,12,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366019⟩, True.intro⟩, True.intro⟩, step366020⟩, step366021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283752 : Forces 13 101 13 [1,8,7,0,11,12,6,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step283753 : Forces 13 101 13 [1,8,7,0,11,0,6,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283754 : Forces 13 101 13 [1,8,7,0,11,0,6,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x99294073182108)] ?_
  decide +kernel

theorem step194936 : Forces 13 101 12 [1,8,7,0,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283751⟩, True.intro⟩, step283752⟩, True.intro⟩, True.intro⟩, step283753⟩, step283754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194937 : Forces 13 101 12 [1,8,7,0,0,11,6,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x653252812938d2c420c2104),(1666,p 0x32992940949c5922106)] ?_
  decide +kernel

theorem step194938 : Forces 13 101 12 [1,8,7,0,0,0,6,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194939 : Forces 13 101 12 [1,8,7,0,0,0,6,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122085 : Forces 13 101 11 [1,8,7,0,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194935⟩, step194936⟩, step194937⟩, True.intro⟩, True.intro⟩, step194938⟩, step194939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66675 : Forces 13 101 10 [1,8,7,0,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122085
  decide +kernel

theorem step31488 : Forces 13 101 9 [1,8,7,0,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66675
  decide +kernel

theorem step66676 : Forces 13 101 10 [1,0,7,8,0,0,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66677 : Forces 13 101 10 [1,9,7,8,0,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66678 : Forces 13 101 10 [1,0,7,8,9,0,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x653252812939118c5122082),(333,p 0x324a521cc60e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step66679 : Forces 13 101 10 [1,0,7,8,0,9,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66680 : Forces 13 101 10 [1,0,7,8,0,0,6,4,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66681 : Forces 13 101 10 [1,0,7,8,0,0,6,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c9a2394818a3162882),(263,p 0xc98940c49c9a2394818a3122082),(263,p 0xc98940c49c8a2394818a3122082),(2369,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31489 : Forces 13 101 9 [1,0,7,8,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66677⟩, True.intro⟩, True.intro⟩, step66678⟩, step66679⟩, True.intro⟩, True.intro⟩, step66680⟩, step66681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66682 : Forces 13 101 10 [1,0,7,0,8,0,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step66683 : Forces 13 101 10 [1,9,7,0,8,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step194940 : Forces 13 101 12 [1,0,7,9,8,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step366022 : Forces 13 101 14 [1,11,7,9,8,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step366023 : Forces 13 101 14 [1,11,7,9,8,13,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step366024 : Forces 13 101 14 [1,11,7,9,8,0,6,4,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step366025 : Forces 13 101 14 [1,11,7,9,8,0,6,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283755 : Forces 13 101 13 [1,11,7,9,8,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366023⟩, True.intro⟩, True.intro⟩, step366024⟩, step366025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194941 : Forces 13 101 12 [1,11,7,9,8,0,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step283755
  decide +kernel

theorem step194942 : Forces 13 101 12 [1,0,7,9,8,11,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step194943 : Forces 13 101 12 [1,0,7,9,8,0,6,4,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x326292314826418a1cc4162882)] ?_
  decide +kernel

theorem step194944 : Forces 13 101 12 [1,0,7,9,8,0,6,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step122086 : Forces 13 101 11 [1,0,7,9,8,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194942⟩, True.intro⟩, True.intro⟩, step194943⟩, step194944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66684 : Forces 13 101 10 [1,0,7,9,8,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122086
  decide +kernel

theorem step66685 : Forces 13 101 10 [1,0,7,0,8,9,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66686 : Forces 13 101 10 [1,0,7,0,8,0,6,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66687 : Forces 13 101 10 [1,0,7,0,8,0,6,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c990628f1883162882),(263,p 0xc98940c49c990628f1883122082),(263,p 0xc98940c49c890628f1883122082),(2369,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step31490 : Forces 13 101 9 [1,0,7,0,8,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66683⟩, True.intro⟩, step66684⟩, True.intro⟩, step66685⟩, True.intro⟩, True.intro⟩, step66686⟩, step66687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31491 : Forces 13 101 9 [1,0,7,0,0,8,6,4,0,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step31492 : Forces 13 101 9 [1,0,7,0,0,0,6,4,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31493 : Forces 13 101 9 [1,0,7,0,0,0,6,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14252 : Forces 13 101 8 [1,0,7,0,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31488⟩, True.intro⟩, step31489⟩, step31490⟩, step31491⟩, True.intro⟩, True.intro⟩, step31492⟩, step31493⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
