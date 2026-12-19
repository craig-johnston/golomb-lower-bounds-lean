import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46458 : Forces 13 101 9 [3,1,0,6,0,0,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46459 : Forces 13 101 9 [3,1,8,6,0,0,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159823 : Forces 13 101 11 [3,1,0,6,8,0,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step159824 : Forces 13 101 11 [3,1,10,6,8,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step244098 : Forces 13 101 12 [3,1,0,6,8,10,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244099 : Forces 13 101 12 [3,1,11,6,8,10,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339935 : Forces 13 101 13 [3,1,0,6,8,10,5,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339936 : Forces 13 101 13 [3,1,12,6,8,10,5,11,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339937 : Forces 13 101 13 [3,1,0,6,8,10,5,11,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step399077 : Forces 13 101 14 [3,1,0,6,8,10,5,11,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399078 : Forces 13 101 14 [3,1,13,6,8,10,5,11,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step399079 : Forces 13 101 14 [3,1,0,6,8,10,5,11,13,12,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step339938 : Forces 13 101 13 [3,1,0,6,8,10,5,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step399077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244100 : Forces 13 101 12 [3,1,0,6,8,10,5,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step339935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339937⟩, step339938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339939 : Forces 13 101 13 [3,1,0,6,8,10,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339940 : Forces 13 101 13 [3,1,12,6,8,10,5,0,11,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step339941 : Forces 13 101 13 [3,1,0,6,8,10,5,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step339942 : Forces 13 101 13 [3,1,0,6,8,10,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step244101 : Forces 13 101 12 [3,1,0,6,8,10,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step339939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339941⟩, True.intro⟩, step339942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244102 : Forces 13 101 12 [3,1,0,6,8,10,5,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step159825 : Forces 13 101 11 [3,1,0,6,8,10,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step244098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244100⟩, step244101⟩, step244102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244103 : Forces 13 101 12 [3,1,0,6,8,0,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244104 : Forces 13 101 12 [3,1,11,6,8,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step339943 : Forces 13 101 13 [3,1,0,6,8,11,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339944 : Forces 13 101 13 [3,1,12,6,8,11,5,10,0,0,7,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step339945 : Forces 13 101 13 [3,1,0,6,8,11,5,10,12,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step339946 : Forces 13 101 13 [3,1,0,6,8,11,5,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step244105 : Forces 13 101 12 [3,1,0,6,8,11,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step339943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339945⟩, step339946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339947 : Forces 13 101 13 [3,1,0,6,8,0,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step339948 : Forces 13 101 13 [3,1,12,6,8,0,5,10,11,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step339949 : Forces 13 101 13 [3,1,0,6,8,12,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339950 : Forces 13 101 13 [3,1,0,6,8,0,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244106 : Forces 13 101 12 [3,1,0,6,8,0,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step339947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339948⟩, True.intro⟩, True.intro⟩, step339949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339951 : Forces 13 101 13 [3,1,0,6,8,0,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step339952 : Forces 13 101 13 [3,1,12,6,8,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step339953 : Forces 13 101 13 [3,1,0,6,8,12,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step399080 : Forces 13 101 14 [3,1,0,6,8,0,5,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399081 : Forces 13 101 14 [3,1,13,6,8,0,5,10,12,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step399082 : Forces 13 101 14 [3,1,0,6,8,13,5,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step339954 : Forces 13 101 13 [3,1,0,6,8,0,5,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step399080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399081⟩, True.intro⟩, True.intro⟩, step399082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244107 : Forces 13 101 12 [3,1,0,6,8,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step339951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339952⟩, True.intro⟩, True.intro⟩, step339953⟩, True.intro⟩, True.intro⟩, step339954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159826 : Forces 13 101 11 [3,1,0,6,8,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step244103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244104⟩, True.intro⟩, True.intro⟩, step244105⟩, True.intro⟩, True.intro⟩, step244106⟩, step244107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244108 : Forces 13 101 12 [3,1,0,6,8,0,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244109 : Forces 13 101 12 [3,1,11,6,8,0,5,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step339955 : Forces 13 101 13 [3,1,0,6,8,11,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339956 : Forces 13 101 13 [3,1,12,6,8,11,5,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399083 : Forces 13 101 14 [3,1,0,6,8,11,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399084 : Forces 13 101 14 [3,1,13,6,8,11,5,12,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step399085 : Forces 13 101 14 [3,1,0,6,8,11,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step339957 : Forces 13 101 13 [3,1,0,6,8,11,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step399083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339958 : Forces 13 101 13 [3,1,0,6,8,11,5,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step244110 : Forces 13 101 12 [3,1,0,6,8,11,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step339955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339957⟩, True.intro⟩, step339958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339959 : Forces 13 101 13 [3,1,0,6,8,0,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step339960 : Forces 13 101 13 [3,1,12,6,8,0,5,11,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step339961 : Forces 13 101 13 [3,1,0,6,8,12,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339962 : Forces 13 101 13 [3,1,0,6,8,0,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244111 : Forces 13 101 12 [3,1,0,6,8,0,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step339959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339960⟩, True.intro⟩, True.intro⟩, step339961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339963 : Forces 13 101 13 [3,1,0,6,8,0,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step339964 : Forces 13 101 13 [3,1,12,6,8,0,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step339965 : Forces 13 101 13 [3,1,0,6,8,12,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step399086 : Forces 13 101 14 [3,1,0,6,8,0,5,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399087 : Forces 13 101 14 [3,1,13,6,8,0,5,12,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step399088 : Forces 13 101 14 [3,1,0,6,8,13,5,12,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step339966 : Forces 13 101 13 [3,1,0,6,8,0,5,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step399086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399087⟩, True.intro⟩, True.intro⟩, step399088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244112 : Forces 13 101 12 [3,1,0,6,8,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step339963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339964⟩, True.intro⟩, True.intro⟩, step339965⟩, True.intro⟩, step339966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159827 : Forces 13 101 11 [3,1,0,6,8,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step244108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244109⟩, True.intro⟩, True.intro⟩, step244110⟩, True.intro⟩, step244111⟩, True.intro⟩, step244112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244113 : Forces 13 101 12 [3,1,0,6,8,0,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244114 : Forces 13 101 12 [3,1,11,6,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244115 : Forces 13 101 12 [3,1,0,6,8,11,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step339967 : Forces 13 101 13 [3,1,0,6,8,0,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step339968 : Forces 13 101 13 [3,1,12,6,8,0,5,11,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339969 : Forces 13 101 13 [3,1,0,6,8,12,5,11,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step399089 : Forces 13 101 14 [3,1,0,6,8,0,5,11,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399090 : Forces 13 101 14 [3,1,13,6,8,0,5,11,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399091 : Forces 13 101 14 [3,1,0,6,8,13,5,11,12,10,7,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step339970 : Forces 13 101 13 [3,1,0,6,8,0,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step399089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399090⟩, True.intro⟩, True.intro⟩, step399091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244116 : Forces 13 101 12 [3,1,0,6,8,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step339967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339968⟩, True.intro⟩, True.intro⟩, step339969⟩, True.intro⟩, True.intro⟩, step339970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339971 : Forces 13 101 13 [3,1,0,6,8,0,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step339972 : Forces 13 101 13 [3,1,12,6,8,0,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339973 : Forces 13 101 13 [3,1,0,6,8,12,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step339974 : Forces 13 101 13 [3,1,0,6,8,0,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244117 : Forces 13 101 12 [3,1,0,6,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step339971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339972⟩, True.intro⟩, True.intro⟩, step339973⟩, True.intro⟩, step339974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159828 : Forces 13 101 11 [3,1,0,6,8,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step244113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244114⟩, True.intro⟩, True.intro⟩, step244115⟩, True.intro⟩, step244116⟩, step244117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95322 : Forces 13 101 10 [3,1,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159824⟩, True.intro⟩, True.intro⟩, step159825⟩, True.intro⟩, step159826⟩, step159827⟩, step159828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46460 : Forces 13 101 9 [3,1,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95322
  decide +kernel

theorem step159829 : Forces 13 101 11 [3,1,0,6,0,8,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159830 : Forces 13 101 11 [3,1,10,6,0,8,5,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step244118 : Forces 13 101 12 [3,1,0,6,10,8,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244119 : Forces 13 101 12 [3,1,11,6,10,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step244120 : Forces 13 101 12 [3,1,0,6,10,8,5,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step339975 : Forces 13 101 13 [3,1,0,6,10,8,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339976 : Forces 13 101 13 [3,1,12,6,10,8,5,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339977 : Forces 13 101 13 [3,1,0,6,10,8,5,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step339978 : Forces 13 101 13 [3,1,0,6,10,8,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step244121 : Forces 13 101 12 [3,1,0,6,10,8,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step339975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339977⟩, True.intro⟩, step339978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244122 : Forces 13 101 12 [3,1,0,6,10,8,5,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step159831 : Forces 13 101 11 [3,1,0,6,10,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step244118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244120⟩, step244121⟩, step244122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244123 : Forces 13 101 12 [3,1,0,6,0,8,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244124 : Forces 13 101 12 [3,1,11,6,0,8,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step339979 : Forces 13 101 13 [3,1,0,6,11,8,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339980 : Forces 13 101 13 [3,1,12,6,11,8,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339981 : Forces 13 101 13 [3,1,0,6,11,8,5,10,12,0,7,2] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step339982 : Forces 13 101 13 [3,1,0,6,11,8,5,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step244125 : Forces 13 101 12 [3,1,0,6,11,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step339979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339981⟩, step339982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339983 : Forces 13 101 13 [3,1,0,6,0,8,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339984 : Forces 13 101 13 [3,1,12,6,0,8,5,10,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339985 : Forces 13 101 13 [3,1,0,6,12,8,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339986 : Forces 13 101 13 [3,1,0,6,0,8,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244126 : Forces 13 101 12 [3,1,0,6,0,8,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step339983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339984⟩, True.intro⟩, step339985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339987 : Forces 13 101 13 [3,1,0,6,0,8,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339988 : Forces 13 101 13 [3,1,12,6,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step339989 : Forces 13 101 13 [3,1,0,6,12,8,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step339990 : Forces 13 101 13 [3,1,0,6,0,8,5,10,12,11,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step244127 : Forces 13 101 12 [3,1,0,6,0,8,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step339987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339988⟩, True.intro⟩, step339989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159832 : Forces 13 101 11 [3,1,0,6,0,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step244123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244124⟩, True.intro⟩, step244125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244126⟩, step244127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244128 : Forces 13 101 12 [3,1,0,6,0,8,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244129 : Forces 13 101 12 [3,1,11,6,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step339991 : Forces 13 101 13 [3,1,0,6,11,8,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339992 : Forces 13 101 13 [3,1,12,6,11,8,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339993 : Forces 13 101 13 [3,1,0,6,11,8,5,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step339994 : Forces 13 101 13 [3,1,0,6,11,8,5,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step244130 : Forces 13 101 12 [3,1,0,6,11,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step339991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339993⟩, True.intro⟩, step339994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339995 : Forces 13 101 13 [3,1,0,6,0,8,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339996 : Forces 13 101 13 [3,1,12,6,0,8,5,11,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339997 : Forces 13 101 13 [3,1,0,6,12,8,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339998 : Forces 13 101 13 [3,1,0,6,0,8,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244131 : Forces 13 101 12 [3,1,0,6,0,8,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step339995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339996⟩, True.intro⟩, step339997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339999 : Forces 13 101 13 [3,1,0,6,0,8,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340000 : Forces 13 101 13 [3,1,12,6,0,8,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step340001 : Forces 13 101 13 [3,1,0,6,12,8,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step340002 : Forces 13 101 13 [3,1,0,6,0,8,5,12,10,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step244132 : Forces 13 101 12 [3,1,0,6,0,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step339999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340000⟩, True.intro⟩, step340001⟩, True.intro⟩, True.intro⟩, step340002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159833 : Forces 13 101 11 [3,1,0,6,0,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step244128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244129⟩, True.intro⟩, step244130⟩, True.intro⟩, True.intro⟩, step244131⟩, True.intro⟩, step244132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244133 : Forces 13 101 12 [3,1,0,6,0,8,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244134 : Forces 13 101 12 [3,1,11,6,0,8,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244135 : Forces 13 101 12 [3,1,0,6,11,8,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step340003 : Forces 13 101 13 [3,1,0,6,0,8,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340004 : Forces 13 101 13 [3,1,12,6,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step430254 : Forces 13 101 15 [3,1,0,6,12,8,5,11,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430255 : Forces 13 101 15 [3,1,14,6,12,8,5,11,0,10,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step430256 : Forces 13 101 15 [3,1,0,6,12,8,5,11,14,10,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step399092 : Forces 13 101 14 [3,1,0,6,12,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step430254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340005 : Forces 13 101 13 [3,1,0,6,12,8,5,11,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step399092
  decide +kernel

theorem step430257 : Forces 13 101 15 [3,1,0,6,0,8,5,11,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430258 : Forces 13 101 15 [3,1,14,6,0,8,5,11,12,10,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step430259 : Forces 13 101 15 [3,1,0,6,14,8,5,11,12,10,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step399093 : Forces 13 101 14 [3,1,0,6,0,8,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step430257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430258⟩, True.intro⟩, step430259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340006 : Forces 13 101 13 [3,1,0,6,0,8,5,11,12,10,7,2] [] Required := by
  refine advance 5 7 ?_ step399093
  decide +kernel

theorem step244136 : Forces 13 101 12 [3,1,0,6,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step340003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340004⟩, True.intro⟩, step340005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340007 : Forces 13 101 13 [3,1,0,6,0,8,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340008 : Forces 13 101 13 [3,1,12,6,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step430260 : Forces 13 101 15 [3,1,0,6,12,8,5,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430261 : Forces 13 101 15 [3,1,14,6,12,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step430262 : Forces 13 101 15 [3,1,0,6,12,8,5,14,11,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step399094 : Forces 13 101 14 [3,1,0,6,12,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step430260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340009 : Forces 13 101 13 [3,1,0,6,12,8,5,0,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step399094
  decide +kernel

theorem step340010 : Forces 13 101 13 [3,1,0,6,0,8,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244137 : Forces 13 101 12 [3,1,0,6,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step340007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340008⟩, True.intro⟩, step340009⟩, True.intro⟩, True.intro⟩, step340010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159834 : Forces 13 101 11 [3,1,0,6,0,8,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step244133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244134⟩, True.intro⟩, step244135⟩, True.intro⟩, True.intro⟩, step244136⟩, step244137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95323 : Forces 13 101 10 [3,1,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159830⟩, True.intro⟩, step159831⟩, True.intro⟩, True.intro⟩, step159832⟩, step159833⟩, step159834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46461 : Forces 13 101 9 [3,1,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95323
  decide +kernel

theorem step159835 : Forces 13 101 11 [3,1,0,6,0,0,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step159836 : Forces 13 101 11 [3,1,10,6,0,0,5,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step244138 : Forces 13 101 12 [3,1,0,6,10,0,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244139 : Forces 13 101 12 [3,1,11,6,10,0,5,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step244140 : Forces 13 101 12 [3,1,0,6,10,11,5,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step340011 : Forces 13 101 13 [3,1,0,6,10,0,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340012 : Forces 13 101 13 [3,1,12,6,10,0,5,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step340013 : Forces 13 101 13 [3,1,0,6,10,12,5,8,11,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340014 : Forces 13 101 13 [3,1,0,6,10,0,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244141 : Forces 13 101 12 [3,1,0,6,10,0,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step340011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340012⟩, True.intro⟩, True.intro⟩, step340013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340015 : Forces 13 101 13 [3,1,0,6,10,0,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340016 : Forces 13 101 13 [3,1,12,6,10,0,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step430263 : Forces 13 101 15 [3,1,0,6,10,12,5,8,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430264 : Forces 13 101 15 [3,1,14,6,10,12,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step430265 : Forces 13 101 15 [3,1,0,6,10,12,5,8,14,11,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step399095 : Forces 13 101 14 [3,1,0,6,10,12,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step430263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340017 : Forces 13 101 13 [3,1,0,6,10,12,5,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step399095
  decide +kernel

theorem step340018 : Forces 13 101 13 [3,1,0,6,10,0,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244142 : Forces 13 101 12 [3,1,0,6,10,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step340015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340016⟩, True.intro⟩, True.intro⟩, step340017⟩, True.intro⟩, True.intro⟩, step340018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159837 : Forces 13 101 11 [3,1,0,6,10,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step244138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244139⟩, True.intro⟩, True.intro⟩, step244140⟩, True.intro⟩, True.intro⟩, step244141⟩, step244142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244143 : Forces 13 101 12 [3,1,0,6,0,10,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244144 : Forces 13 101 12 [3,1,11,6,0,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340019 : Forces 13 101 13 [3,1,0,6,11,10,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340020 : Forces 13 101 13 [3,1,12,6,11,10,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340021 : Forces 13 101 13 [3,1,0,6,11,10,5,8,12,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340022 : Forces 13 101 13 [3,1,0,6,11,10,5,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step244145 : Forces 13 101 12 [3,1,0,6,11,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step340019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340021⟩, step340022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340023 : Forces 13 101 13 [3,1,0,6,0,10,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340024 : Forces 13 101 13 [3,1,12,6,0,10,5,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step430266 : Forces 13 101 15 [3,1,0,6,12,10,5,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430267 : Forces 13 101 15 [3,1,14,6,12,10,5,8,11,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step430268 : Forces 13 101 15 [3,1,0,6,12,10,5,8,11,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step399096 : Forces 13 101 14 [3,1,0,6,12,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step430266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340025 : Forces 13 101 13 [3,1,0,6,12,10,5,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step399096
  decide +kernel

theorem step340026 : Forces 13 101 13 [3,1,0,6,0,10,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244146 : Forces 13 101 12 [3,1,0,6,0,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step340023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340024⟩, True.intro⟩, step340025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340027 : Forces 13 101 13 [3,1,0,6,0,10,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340028 : Forces 13 101 13 [3,1,12,6,0,10,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step340029 : Forces 13 101 13 [3,1,0,6,12,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step340030 : Forces 13 101 13 [3,1,0,6,0,10,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244147 : Forces 13 101 12 [3,1,0,6,0,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step340027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340028⟩, True.intro⟩, step340029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159838 : Forces 13 101 11 [3,1,0,6,0,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step244143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244144⟩, True.intro⟩, step244145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244146⟩, step244147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244148 : Forces 13 101 12 [3,1,0,6,0,0,5,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244149 : Forces 13 101 12 [3,1,11,6,0,0,5,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step340031 : Forces 13 101 13 [3,1,0,6,11,0,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340032 : Forces 13 101 13 [3,1,12,6,11,0,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step340033 : Forces 13 101 13 [3,1,0,6,11,12,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step340034 : Forces 13 101 13 [3,1,0,6,11,0,5,8,10,12,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step244150 : Forces 13 101 12 [3,1,0,6,11,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step340031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340032⟩, True.intro⟩, True.intro⟩, step340033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340035 : Forces 13 101 13 [3,1,0,6,0,11,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340036 : Forces 13 101 13 [3,1,12,6,0,11,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step340037 : Forces 13 101 13 [3,1,0,6,12,11,5,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340038 : Forces 13 101 13 [3,1,0,6,0,11,5,8,10,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step244151 : Forces 13 101 12 [3,1,0,6,0,11,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step340035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340036⟩, True.intro⟩, step340037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244152 : Forces 13 101 12 [3,1,0,6,0,0,5,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159839 : Forces 13 101 11 [3,1,0,6,0,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step244148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244149⟩, True.intro⟩, step244150⟩, step244151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244153 : Forces 13 101 12 [3,1,0,6,0,0,5,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244154 : Forces 13 101 12 [3,1,11,6,0,0,5,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244155 : Forces 13 101 12 [3,1,0,6,11,0,5,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step340039 : Forces 13 101 13 [3,1,0,6,0,11,5,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340040 : Forces 13 101 13 [3,1,12,6,0,11,5,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step430269 : Forces 13 101 15 [3,1,0,6,12,11,5,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430270 : Forces 13 101 15 [3,1,14,6,12,11,5,8,0,10,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step430271 : Forces 13 101 15 [3,1,0,6,12,11,5,8,14,10,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step399097 : Forces 13 101 14 [3,1,0,6,12,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step430269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340041 : Forces 13 101 13 [3,1,0,6,12,11,5,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step399097
  decide +kernel

theorem step430272 : Forces 13 101 15 [3,1,0,6,0,11,5,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430273 : Forces 13 101 15 [3,1,14,6,0,11,5,8,12,10,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step430274 : Forces 13 101 15 [3,1,0,6,14,11,5,8,12,10,7,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step399098 : Forces 13 101 14 [3,1,0,6,0,11,5,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step430272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430273⟩, True.intro⟩, step430274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340042 : Forces 13 101 13 [3,1,0,6,0,11,5,8,12,10,7,2] [] Required := by
  refine advance 6 8 ?_ step399098
  decide +kernel

theorem step244156 : Forces 13 101 12 [3,1,0,6,0,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step340039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340040⟩, True.intro⟩, step340041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244157 : Forces 13 101 12 [3,1,0,6,0,0,5,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159840 : Forces 13 101 11 [3,1,0,6,0,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step244153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244154⟩, True.intro⟩, step244155⟩, step244156⟩, True.intro⟩, True.intro⟩, step244157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95324 : Forces 13 101 10 [3,1,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159836⟩, True.intro⟩, step159837⟩, step159838⟩, True.intro⟩, True.intro⟩, step159839⟩, step159840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46462 : Forces 13 101 9 [3,1,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95324
  decide +kernel

theorem step159841 : Forces 13 101 11 [3,1,0,6,0,0,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step159842 : Forces 13 101 11 [3,1,10,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step244158 : Forces 13 101 12 [3,1,0,6,10,0,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244159 : Forces 13 101 12 [3,1,11,6,10,0,5,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step244160 : Forces 13 101 12 [3,1,0,6,10,11,5,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244161 : Forces 13 101 12 [3,1,0,6,10,0,5,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340043 : Forces 13 101 13 [3,1,0,6,10,0,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340044 : Forces 13 101 13 [3,1,12,6,10,0,5,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step340045 : Forces 13 101 13 [3,1,0,6,10,12,5,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step340046 : Forces 13 101 13 [3,1,0,6,10,0,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244162 : Forces 13 101 12 [3,1,0,6,10,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step340043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340044⟩, True.intro⟩, True.intro⟩, step340045⟩, True.intro⟩, step340046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159843 : Forces 13 101 11 [3,1,0,6,10,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step244158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244159⟩, True.intro⟩, True.intro⟩, step244160⟩, True.intro⟩, step244161⟩, True.intro⟩, step244162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244163 : Forces 13 101 12 [3,1,0,6,0,10,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244164 : Forces 13 101 12 [3,1,11,6,0,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340047 : Forces 13 101 13 [3,1,0,6,11,10,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340048 : Forces 13 101 13 [3,1,12,6,11,10,5,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step340049 : Forces 13 101 13 [3,1,0,6,11,10,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340050 : Forces 13 101 13 [3,1,0,6,11,10,5,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step244165 : Forces 13 101 12 [3,1,0,6,11,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step340047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340049⟩, True.intro⟩, step340050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340051 : Forces 13 101 13 [3,1,0,6,0,10,5,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340052 : Forces 13 101 13 [3,1,12,6,0,10,5,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step399099 : Forces 13 101 14 [3,1,0,6,12,10,5,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399100 : Forces 13 101 14 [3,1,13,6,12,10,5,11,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step399101 : Forces 13 101 14 [3,1,0,6,12,10,5,11,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step340053 : Forces 13 101 13 [3,1,0,6,12,10,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step399099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340054 : Forces 13 101 13 [3,1,0,6,0,10,5,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244166 : Forces 13 101 12 [3,1,0,6,0,10,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step340051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340052⟩, True.intro⟩, step340053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340055 : Forces 13 101 13 [3,1,0,6,0,10,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340056 : Forces 13 101 13 [3,1,12,6,0,10,5,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step340057 : Forces 13 101 13 [3,1,0,6,12,10,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step340058 : Forces 13 101 13 [3,1,0,6,0,10,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244167 : Forces 13 101 12 [3,1,0,6,0,10,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step340055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340056⟩, True.intro⟩, step340057⟩, True.intro⟩, True.intro⟩, step340058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159844 : Forces 13 101 11 [3,1,0,6,0,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step244163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244164⟩, True.intro⟩, step244165⟩, True.intro⟩, True.intro⟩, step244166⟩, True.intro⟩, step244167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244168 : Forces 13 101 12 [3,1,0,6,0,0,5,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244169 : Forces 13 101 12 [3,1,11,6,0,0,5,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step340059 : Forces 13 101 13 [3,1,0,6,11,0,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340060 : Forces 13 101 13 [3,1,12,6,11,0,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step340061 : Forces 13 101 13 [3,1,0,6,11,12,5,10,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step340062 : Forces 13 101 13 [3,1,0,6,11,0,5,10,8,12,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step244170 : Forces 13 101 12 [3,1,0,6,11,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step340059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340060⟩, True.intro⟩, True.intro⟩, step340061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340063 : Forces 13 101 13 [3,1,0,6,0,11,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340064 : Forces 13 101 13 [3,1,12,6,0,11,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step340065 : Forces 13 101 13 [3,1,0,6,12,11,5,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340066 : Forces 13 101 13 [3,1,0,6,0,11,5,10,8,12,7,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step244171 : Forces 13 101 12 [3,1,0,6,0,11,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step340063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340064⟩, True.intro⟩, step340065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244172 : Forces 13 101 12 [3,1,0,6,0,0,5,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159845 : Forces 13 101 11 [3,1,0,6,0,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step244168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244169⟩, True.intro⟩, step244170⟩, step244171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244173 : Forces 13 101 12 [3,1,0,6,0,0,5,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244174 : Forces 13 101 12 [3,1,11,6,0,0,5,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244175 : Forces 13 101 12 [3,1,0,6,11,0,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step340067 : Forces 13 101 13 [3,1,0,6,0,11,5,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340068 : Forces 13 101 13 [3,1,12,6,0,11,5,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step340069 : Forces 13 101 13 [3,1,0,6,12,11,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step340070 : Forces 13 101 13 [3,1,0,6,0,11,5,12,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244176 : Forces 13 101 12 [3,1,0,6,0,11,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step340067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340068⟩, True.intro⟩, step340069⟩, True.intro⟩, True.intro⟩, step340070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244177 : Forces 13 101 12 [3,1,0,6,0,0,5,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159846 : Forces 13 101 11 [3,1,0,6,0,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step244173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244174⟩, True.intro⟩, step244175⟩, step244176⟩, True.intro⟩, step244177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95325 : Forces 13 101 10 [3,1,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159842⟩, True.intro⟩, step159843⟩, step159844⟩, True.intro⟩, step159845⟩, True.intro⟩, step159846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46463 : Forces 13 101 9 [3,1,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95325
  decide +kernel

theorem step159847 : Forces 13 101 11 [3,1,0,6,0,0,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step159848 : Forces 13 101 11 [3,1,10,6,0,0,5,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step244178 : Forces 13 101 12 [3,1,0,6,10,0,5,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244179 : Forces 13 101 12 [3,1,11,6,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step244180 : Forces 13 101 12 [3,1,0,6,10,11,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244181 : Forces 13 101 12 [3,1,0,6,10,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340071 : Forces 13 101 13 [3,1,0,6,10,0,5,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340072 : Forces 13 101 13 [3,1,12,6,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step340073 : Forces 13 101 13 [3,1,0,6,10,12,5,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340074 : Forces 13 101 13 [3,1,0,6,10,0,5,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244182 : Forces 13 101 12 [3,1,0,6,10,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step340071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340072⟩, True.intro⟩, True.intro⟩, step340073⟩, True.intro⟩, step340074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159849 : Forces 13 101 11 [3,1,0,6,10,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step244178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244179⟩, True.intro⟩, True.intro⟩, step244180⟩, True.intro⟩, step244181⟩, step244182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159850 : Forces 13 101 11 [3,1,0,6,0,10,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159851 : Forces 13 101 11 [3,1,0,6,0,0,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step244183 : Forces 13 101 12 [3,1,0,6,0,0,5,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244184 : Forces 13 101 12 [3,1,11,6,0,0,5,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step244185 : Forces 13 101 12 [3,1,0,6,11,0,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step340075 : Forces 13 101 13 [3,1,0,6,0,11,5,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340076 : Forces 13 101 13 [3,1,12,6,0,11,5,0,10,8,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step340077 : Forces 13 101 13 [3,1,0,6,12,11,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step340078 : Forces 13 101 13 [3,1,0,6,0,11,5,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244186 : Forces 13 101 12 [3,1,0,6,0,11,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step340075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340076⟩, True.intro⟩, step340077⟩, True.intro⟩, True.intro⟩, step340078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244187 : Forces 13 101 12 [3,1,0,6,0,0,5,11,10,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step159852 : Forces 13 101 11 [3,1,0,6,0,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step244183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244184⟩, True.intro⟩, step244185⟩, step244186⟩, True.intro⟩, step244187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95326 : Forces 13 101 10 [3,1,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159848⟩, True.intro⟩, step159849⟩, step159850⟩, True.intro⟩, step159851⟩, step159852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46464 : Forces 13 101 9 [3,1,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95326
  decide +kernel

theorem step20354 : Forces 13 101 8 [3,1,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46459⟩, True.intro⟩, step46460⟩, step46461⟩, True.intro⟩, step46462⟩, step46463⟩, step46464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20355 : Forces 13 101 8 [3,1,0,0,6,0,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step20356 : Forces 13 101 8 [3,1,7,0,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb2caa520e44831468a41852082902),(555,p 0xcb2caa4a0e44831468a41852082902),(278,p 0x1955321081e318a),(1389,p 0x6554c8420318c)] ?_
  decide +kernel

end Pure13L101
