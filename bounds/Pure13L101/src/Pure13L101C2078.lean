import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9287 : Forces 13 101 7 [0,1,0,4,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d344729058a310b),(1,p 0x196534d13c62904883109),(1,p 0x194d344f3452903863107),(6,p 0x3)] ?_
  decide +kernel

theorem step47884 : Forces 13 101 9 [6,1,0,4,0,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step47885 : Forces 13 101 9 [6,1,8,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step47886 : Forces 13 101 9 [6,1,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x6596534c831439882c518828c2),(286,p 0x6594d144831439882c518820c2)] ?_
  decide +kernel

theorem step97997 : Forces 13 101 10 [6,1,0,4,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97998 : Forces 13 101 10 [6,1,9,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step97999 : Forces 13 101 10 [6,1,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x32cb2992730839439c82c518828c2),(286,p 0x32ca6890730739439c82c518820c2),(286,p 0x2d4a2239ce)] ?_
  decide +kernel

theorem step163934 : Forces 13 101 11 [6,1,0,4,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step163935 : Forces 13 101 11 [6,1,10,4,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step163936 : Forces 13 101 11 [6,1,0,4,10,8,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step250882 : Forces 13 101 12 [6,1,0,4,0,8,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250883 : Forces 13 101 12 [6,1,11,4,0,8,9,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step250884 : Forces 13 101 12 [6,1,0,4,11,8,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step250885 : Forces 13 101 12 [6,1,0,4,0,8,9,10,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629231482239482c518828c2),(666,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step347743 : Forces 13 101 13 [6,1,0,4,0,8,9,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347744 : Forces 13 101 13 [6,1,12,4,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347745 : Forces 13 101 13 [6,1,0,4,12,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347746 : Forces 13 101 13 [6,1,0,4,0,8,9,10,12,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step250886 : Forces 13 101 12 [6,1,0,4,0,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step347743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347744⟩, True.intro⟩, step347745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163937 : Forces 13 101 11 [6,1,0,4,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step250882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250883⟩, True.intro⟩, step250884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250885⟩, step250886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163938 : Forces 13 101 11 [6,1,0,4,0,8,9,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e25062239482c518828c2),(666,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163939 : Forces 13 101 11 [6,1,0,4,0,8,9,0,0,10,3,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step98000 : Forces 13 101 10 [6,1,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step163934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163935⟩, True.intro⟩, step163936⟩, True.intro⟩, True.intro⟩, step163937⟩, step163938⟩, step163939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163940 : Forces 13 101 11 [6,1,0,4,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163941 : Forces 13 101 11 [6,1,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163942 : Forces 13 101 11 [6,1,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250887 : Forces 13 101 12 [6,1,0,4,0,8,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250888 : Forces 13 101 12 [6,1,11,4,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step250889 : Forces 13 101 12 [6,1,0,4,11,8,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step250890 : Forces 13 101 12 [6,1,0,4,0,8,10,9,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629231482239482c518828c2),(666,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step347747 : Forces 13 101 13 [6,1,0,4,0,8,10,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347748 : Forces 13 101 13 [6,1,12,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347749 : Forces 13 101 13 [6,1,0,4,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347750 : Forces 13 101 13 [6,1,0,4,0,8,10,9,12,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step250891 : Forces 13 101 12 [6,1,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step347747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347748⟩, True.intro⟩, step347749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163943 : Forces 13 101 11 [6,1,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step250887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250888⟩, True.intro⟩, step250889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250890⟩, step250891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163944 : Forces 13 101 11 [6,1,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a41324e62239482c518828c2),(666,p 0xc98a49320e61e314824418820c2)] ?_
  decide +kernel

theorem step163945 : Forces 13 101 11 [6,1,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(213,p 0xc98941324e622414834618828c2),(638,p 0xc98941320e61e39482c518820c2),(426,p 0xc92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step98001 : Forces 13 101 10 [6,1,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step163940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163941⟩, True.intro⟩, step163942⟩, True.intro⟩, step163943⟩, True.intro⟩, step163944⟩, step163945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98002 : Forces 13 101 10 [6,1,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629265324e62239482c518828c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step98003 : Forces 13 101 10 [6,1,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1965320e61e39482c518820c2),(2,p 0x194d120e61e314824418820c2),(1,p 0x4d11ce7162948)] ?_
  decide +kernel

theorem step47887 : Forces 13 101 9 [6,1,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step97997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97998⟩, True.intro⟩, step97999⟩, True.intro⟩, step98000⟩, step98001⟩, step98002⟩, step98003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98004 : Forces 13 101 10 [6,1,0,4,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98005 : Forces 13 101 10 [6,1,9,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step98006 : Forces 13 101 10 [6,1,0,4,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x32caa4a0e44731439882c518820c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step163946 : Forces 13 101 11 [6,1,0,4,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step163947 : Forces 13 101 11 [6,1,10,4,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step163948 : Forces 13 101 11 [6,1,0,4,10,9,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step250892 : Forces 13 101 12 [6,1,0,4,0,9,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250893 : Forces 13 101 12 [6,1,11,4,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step250894 : Forces 13 101 12 [6,1,0,4,11,9,8,10,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250895 : Forces 13 101 12 [6,1,0,4,0,9,8,10,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629231482239482c518828c2),(666,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step347751 : Forces 13 101 13 [6,1,0,4,0,9,8,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347752 : Forces 13 101 13 [6,1,12,4,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347753 : Forces 13 101 13 [6,1,0,4,12,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347754 : Forces 13 101 13 [6,1,0,4,0,9,8,10,12,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step250896 : Forces 13 101 12 [6,1,0,4,0,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step347751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347752⟩, True.intro⟩, step347753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163949 : Forces 13 101 11 [6,1,0,4,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step250892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250893⟩, True.intro⟩, step250894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250895⟩, step250896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163950 : Forces 13 101 11 [6,1,0,4,0,9,8,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e25062239482c518828c2),(666,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163951 : Forces 13 101 11 [6,1,0,4,0,9,8,0,0,10,3,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step98007 : Forces 13 101 10 [6,1,0,4,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step163946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163947⟩, True.intro⟩, step163948⟩, True.intro⟩, True.intro⟩, step163949⟩, step163950⟩, step163951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163952 : Forces 13 101 11 [6,1,0,4,0,0,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163953 : Forces 13 101 11 [6,1,10,4,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step163954 : Forces 13 101 11 [6,1,0,4,10,0,8,9,0,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step250897 : Forces 13 101 12 [6,1,0,4,0,10,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250898 : Forces 13 101 12 [6,1,11,4,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step250899 : Forces 13 101 12 [6,1,0,4,11,10,8,9,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250900 : Forces 13 101 12 [6,1,0,4,0,10,8,9,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629231482239482c518828c2),(666,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step347755 : Forces 13 101 13 [6,1,0,4,0,10,8,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347756 : Forces 13 101 13 [6,1,12,4,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347757 : Forces 13 101 13 [6,1,0,4,12,10,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347758 : Forces 13 101 13 [6,1,0,4,0,10,8,9,12,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step250901 : Forces 13 101 12 [6,1,0,4,0,10,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step347755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347756⟩, True.intro⟩, step347757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163955 : Forces 13 101 11 [6,1,0,4,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step250897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250898⟩, True.intro⟩, step250899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250900⟩, step250901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163956 : Forces 13 101 11 [6,1,0,4,0,0,8,9,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a48c5209a239482c518828c2),(666,p 0x64c52489e314824418820c2)] ?_
  decide +kernel

theorem step163957 : Forces 13 101 11 [6,1,0,4,0,0,8,9,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98940949c89e39482c518820c2),(1,p 0xc94940949c89e39482c518820c2)] ?_
  decide +kernel

theorem step98008 : Forces 13 101 10 [6,1,0,4,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step163952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163953⟩, True.intro⟩, step163954⟩, step163955⟩, True.intro⟩, True.intro⟩, step163956⟩, step163957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98009 : Forces 13 101 10 [6,1,0,4,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step98010 : Forces 13 101 10 [6,1,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(714,p 0x195c941c89e39482c518820c2),(715,p 0x194c941c89e314824418820c2),(714,p 0x21081a294a)] ?_
  decide +kernel

theorem step47888 : Forces 13 101 9 [6,1,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98005⟩, True.intro⟩, step98006⟩, step98007⟩, True.intro⟩, step98008⟩, step98009⟩, step98010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98011 : Forces 13 101 10 [6,1,0,4,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98012 : Forces 13 101 10 [6,1,9,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98013 : Forces 13 101 10 [6,1,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163958 : Forces 13 101 11 [6,1,0,4,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163959 : Forces 13 101 11 [6,1,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163960 : Forces 13 101 11 [6,1,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250902 : Forces 13 101 12 [6,1,0,4,0,9,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250903 : Forces 13 101 12 [6,1,11,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step250904 : Forces 13 101 12 [6,1,0,4,11,9,10,8,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250905 : Forces 13 101 12 [6,1,0,4,0,9,10,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step347759 : Forces 13 101 13 [6,1,0,4,0,9,10,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347760 : Forces 13 101 13 [6,1,12,4,0,9,10,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347761 : Forces 13 101 13 [6,1,0,4,12,9,10,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347762 : Forces 13 101 13 [6,1,0,4,0,9,10,8,12,11,3,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step250906 : Forces 13 101 12 [6,1,0,4,0,9,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step347759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347760⟩, True.intro⟩, step347761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163961 : Forces 13 101 11 [6,1,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step250902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250903⟩, True.intro⟩, step250904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250905⟩, step250906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163962 : Forces 13 101 11 [6,1,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a41324e62239482c518828c2),(666,p 0xc98a49320e61e314824418820c2)] ?_
  decide +kernel

theorem step163963 : Forces 13 101 11 [6,1,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10003 [(213,p 0xc98941324e622414834618828c2),(638,p 0xc98941320e61e39482c518820c2),(426,p 0xc92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step98014 : Forces 13 101 10 [6,1,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step163958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163959⟩, True.intro⟩, step163960⟩, True.intro⟩, step163961⟩, True.intro⟩, step163962⟩, step163963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163964 : Forces 13 101 11 [6,1,0,4,0,0,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163965 : Forces 13 101 11 [6,1,10,4,0,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step163966 : Forces 13 101 11 [6,1,0,4,10,0,9,8,0,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step250907 : Forces 13 101 12 [6,1,0,4,0,10,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250908 : Forces 13 101 12 [6,1,11,4,0,10,9,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step250909 : Forces 13 101 12 [6,1,0,4,11,10,9,8,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250910 : Forces 13 101 12 [6,1,0,4,0,10,9,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step347763 : Forces 13 101 13 [6,1,0,4,0,10,9,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347764 : Forces 13 101 13 [6,1,12,4,0,10,9,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step347765 : Forces 13 101 13 [6,1,0,4,12,10,9,8,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step347766 : Forces 13 101 13 [6,1,0,4,0,10,9,8,12,11,3,2] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step250911 : Forces 13 101 12 [6,1,0,4,0,10,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step347763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347764⟩, True.intro⟩, step347765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163967 : Forces 13 101 11 [6,1,0,4,0,10,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step250907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250908⟩, True.intro⟩, step250909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250910⟩, step250911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163968 : Forces 13 101 11 [6,1,0,4,0,0,9,8,10,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step163969 : Forces 13 101 11 [6,1,0,4,0,0,9,8,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98940949c89e39482c518820c2),(1,p 0xc94940949c89e39482c518820c2)] ?_
  decide +kernel

theorem step98015 : Forces 13 101 10 [6,1,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step163964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163965⟩, True.intro⟩, step163966⟩, step163967⟩, True.intro⟩, True.intro⟩, step163968⟩, step163969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98016 : Forces 13 101 10 [6,1,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 51 [(2,p 0x32629231482a9a239482c518828c2),(1,p 0x3262923148269a239482c518828c2),(2,p 0x3262923148269a231482c518828c2),(1,p 0x1929492689a294824418820c2)] ?_
  decide +kernel

theorem step98017 : Forces 13 101 10 [6,1,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(714,p 0x1931282689e39482c518820c2),(715,p 0x1925282289a314824418820c2),(1428,p 0x79a294a)] ?_
  decide +kernel

theorem step47889 : Forces 13 101 9 [6,1,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98012⟩, True.intro⟩, step98013⟩, step98014⟩, step98015⟩, True.intro⟩, step98016⟩, step98017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47890 : Forces 13 101 9 [6,1,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca69a239482c518828c2),(666,p 0x64c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step47891 : Forces 13 101 9 [6,1,0,4,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(714,p 0x32ba689e31482c518820c2),(715,p 0x329a689e314824418820c2),(1428,p 0x2279a294a)] ?_
  decide +kernel

theorem step20905 : Forces 13 101 8 [6,1,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step47884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47885⟩, True.intro⟩, step47886⟩, step47887⟩, step47888⟩, step47889⟩, step47890⟩, step47891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9288 : Forces 13 101 7 [6,1,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20905
  decide +kernel

theorem step9289 : Forces 13 101 7 [0,1,6,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2ca69a2394814a30a510b),(1,p 0x32ca69a278c5209),(1,p 0x329a689e68a5207),(6,p 0x3)] ?_
  decide +kernel

theorem step9290 : Forces 13 101 7 [0,1,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae990628831068a310b),(117,p 0xcb2ba688e628731058a3109),(118,p 0xcb29a688e62873105883109),(118,p 0xcb29a688e62863104883109),(117,p 0xcb29a288e62863104883109),(353,p 0xcae9a288c62863104883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9291 : Forces 13 101 7 [0,1,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9292 : Forces 13 101 7 [0,1,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2c96839344829068a310b),(117,p 0xcb2b9283913c729058a3109),(118,p 0xcb299283913c72905883109),(118,p 0xcb299283913c62904883109),(117,p 0xcb299083913c62904883109),(353,p 0xcae99083913462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9293 : Forces 13 101 7 [0,1,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xcb262505d344829068a310b),(117,p 0xcb25a504d13c729058a3109),(118,p 0xcb24a504d13c72905883109),(118,p 0xcb24a504d13c62904883109),(117,p 0xcb24a504513c62904883109),(353,p 0xcae4a504513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9294 : Forces 13 101 7 [0,1,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xc98a4995d344829068a310b),(117,p 0xc98a4974d13c729058a3109),(118,p 0xc98a4934d13c72905883109),(118,p 0xc98a4934d13c62904883109),(117,p 0xc98a4934513c62904883109),(353,p 0xc96a4934513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9295 : Forces 13 101 7 [0,1,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 10002 [(471,p 0x6595d344829068a310b),(117,p 0x6574d13c729058a3109),(118,p 0x6534d13c72905883109),(118,p 0x6534d13c62904883109),(117,p 0x6534513c62904883109),(353,p 0x5d34513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3548 : Forces 13 101 6 [0,1,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step9287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9288⟩, True.intro⟩, step9289⟩, True.intro⟩, step9290⟩, step9291⟩, step9292⟩, step9293⟩, step9294⟩, step9295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1135 : Forces 13 101 5 [0,1,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3548
  decide +kernel

theorem step9296 : Forces 13 101 7 [0,1,0,0,4,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d320c51e58a310b),(1,p 0x196534d11cc51a4883109),(1,p 0x194d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

end Pure13L101
