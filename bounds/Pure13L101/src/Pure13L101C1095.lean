import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7197 : Forces 13 101 7 [1,0,0,3,0,0,4,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step7198 : Forces 13 101 7 [1,6,0,3,0,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7199 : Forces 13 101 7 [1,0,6,3,0,0,4,0,0,0,5,2] [] Required := by
  refine priced 10005 [(116,p 0x65964c41caa241481ca3162882),(117,p 0x65964c41c9a241481ca3162882),(310,p 0x6594c941c89e394818a3122082),(504,p 0x6594c941c89e294814a3122082),(465,p 0x6554c941c89a294814a3122082),(116,p 0xca6890838f14a50e1882)] ?_
  decide +kernel

theorem step7200 : Forces 13 101 7 [1,0,0,3,6,0,4,0,0,0,5,2] [] Required := by
  refine priced 10003 [(152,p 0x65964b41c99062883107962882),(454,p 0x65964a41c99062883106962882),(303,p 0x65954941c88e62873105962882),(152,p 0x6594c941c88e62873105922082),(151,p 0x1525290a1082),(606,p 0x294a0a1082),(152,p 0xa1082)] ?_
  decide +kernel

theorem step35042 : Forces 13 101 9 [1,0,0,3,0,6,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step210936 : Forces 13 101 12 [1,8,0,3,0,6,4,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210937 : Forces 13 101 12 [1,8,11,3,0,6,4,0,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6594c941c4a0c3c72902946),(1,p 0x32aa6420e21061a3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step210938 : Forces 13 101 12 [1,8,0,3,11,6,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(145,p 0x19655250712830841442083c618830c2),(290,p 0x19655250712830841442082c418820c2),(869,p 0x6594c941c420c24418820c2),(435,p 0xcaa990838841820c6)] ?_
  decide +kernel

theorem step303506 : Forces 13 101 13 [1,8,0,3,0,6,4,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303507 : Forces 13 101 13 [1,8,12,3,0,6,4,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303508 : Forces 13 101 13 [1,8,0,3,12,6,4,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303509 : Forces 13 101 13 [1,8,0,3,0,6,4,11,12,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step377111 : Forces 13 101 14 [1,8,0,3,0,6,4,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377112 : Forces 13 101 14 [1,8,13,3,0,6,4,11,0,12,5,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step377113 : Forces 13 101 14 [1,8,0,3,13,6,4,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step418254 : Forces 13 101 15 [1,8,0,3,0,6,4,11,13,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418255 : Forces 13 101 15 [1,8,14,3,0,6,4,11,13,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418256 : Forces 13 101 15 [1,8,0,3,14,6,4,11,13,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step377114 : Forces 13 101 14 [1,8,0,3,0,6,4,11,13,12,5,2] [] Required := by
  refine splitGap ?_ step418254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418255⟩, True.intro⟩, step418256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303510 : Forces 13 101 13 [1,8,0,3,0,6,4,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step377111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377112⟩, True.intro⟩, step377113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210939 : Forces 13 101 12 [1,8,0,3,0,6,4,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step303506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303507⟩, True.intro⟩, step303508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303509⟩, step303510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210940 : Forces 13 101 12 [1,8,0,3,0,6,4,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step303511 : Forces 13 101 13 [1,8,0,3,0,6,4,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303512 : Forces 13 101 13 [1,8,12,3,0,6,4,0,0,11,5,2] [] Required := by
  refine priced 10002 [(833,p 0x194c941c420c3c72902946),(834,p 0xca64a0e21061e3148)] ?_
  decide +kernel

theorem step303513 : Forces 13 101 13 [1,8,0,3,12,6,4,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step303514 : Forces 13 101 13 [1,8,0,3,0,6,4,12,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step303515 : Forces 13 101 13 [1,8,0,3,0,6,4,0,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210941 : Forces 13 101 12 [1,8,0,3,0,6,4,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step303511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303512⟩, True.intro⟩, step303513⟩, True.intro⟩, True.intro⟩, step303514⟩, step303515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134623 : Forces 13 101 11 [1,8,0,3,0,6,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step210936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210937⟩, True.intro⟩, step210938⟩, True.intro⟩, True.intro⟩, step210939⟩, step210940⟩, step210941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74768 : Forces 13 101 10 [1,8,0,3,0,6,4,0,0,0,5,2] [] Required := by
  refine advance 5 7 ?_ step134623
  decide +kernel

theorem step35043 : Forces 13 101 9 [1,8,0,3,0,6,4,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74768
  decide +kernel

theorem step35044 : Forces 13 101 9 [1,0,8,3,0,6,4,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32caa4a0e25061e394818a3122082),(1,p 0x529421080a1082)] ?_
  decide +kernel

theorem step35045 : Forces 13 101 9 [1,0,0,3,8,6,4,0,0,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step74769 : Forces 13 101 10 [1,0,0,3,0,6,4,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step74770 : Forces 13 101 10 [1,9,0,3,0,6,4,8,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step74771 : Forces 13 101 10 [1,0,9,3,0,6,4,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74772 : Forces 13 101 10 [1,0,0,3,9,6,4,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step74773 : Forces 13 101 10 [1,0,0,3,0,6,4,8,9,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74774 : Forces 13 101 10 [1,0,0,3,0,6,4,8,0,9,5,2] [] Required := by
  refine priced 9998 [(612,p 0xc98940c49c524c4482907962882),(204,p 0x4a5234529048a1082),(1225,p 0x12948529448a1082),(204,p 0x529448a1082)] ?_
  decide +kernel

theorem step35046 : Forces 13 101 9 [1,0,0,3,0,6,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step74769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74770⟩, step74771⟩, True.intro⟩, step74772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74773⟩, step74774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35047 : Forces 13 101 9 [1,0,0,3,0,6,4,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step74775 : Forces 13 101 10 [1,0,0,3,0,6,4,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step74776 : Forces 13 101 10 [1,9,0,3,0,6,4,0,0,8,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step74777 : Forces 13 101 10 [1,0,9,3,0,6,4,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0xcaa4a0e25061e394818a3122082),(417,p 0xca6420e21061e394818a3122082),(1250,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step74778 : Forces 13 101 10 [1,0,0,3,9,6,4,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step74779 : Forces 13 101 10 [1,0,0,3,0,6,4,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step74780 : Forces 13 101 10 [1,0,0,3,0,6,4,0,9,8,5,2] [] Required := by
  refine priced 10002 [(385,p 0x5c941c4a0c4472905922082),(192,p 0x4c941c420c3c72904922082),(961,p 0x4c941c420c3c62904922082),(193,p 0x4c841c420c3c629048a1082)] ?_
  decide +kernel

theorem step35048 : Forces 13 101 9 [1,0,0,3,0,6,4,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step74775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74776⟩, step74777⟩, True.intro⟩, step74778⟩, True.intro⟩, True.intro⟩, step74779⟩, step74780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15646 : Forces 13 101 8 [1,0,0,3,0,6,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35043⟩, step35044⟩, True.intro⟩, step35045⟩, True.intro⟩, True.intro⟩, step35046⟩, step35047⟩, step35048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7201 : Forces 13 101 7 [1,0,0,3,0,6,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15646
  decide +kernel

theorem step35049 : Forces 13 101 9 [1,0,0,3,0,0,4,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step210942 : Forces 13 101 12 [1,8,0,3,0,0,4,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210943 : Forces 13 101 12 [1,8,11,3,0,0,4,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281293912c52902946)] ?_
  decide +kernel

theorem step303516 : Forces 13 101 13 [1,8,0,3,11,0,4,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377115 : Forces 13 101 14 [1,8,12,3,11,0,4,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step377116 : Forces 13 101 14 [1,8,12,3,11,13,4,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step377117 : Forces 13 101 14 [1,8,12,3,11,0,4,6,13,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step377118 : Forces 13 101 14 [1,8,12,3,11,0,4,6,0,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step303517 : Forces 13 101 13 [1,8,12,3,11,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step377115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377116⟩, True.intro⟩, True.intro⟩, step377117⟩, step377118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303518 : Forces 13 101 13 [1,8,0,3,11,12,4,6,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x32c98940a49c4a4c34518828c2),(270,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step303519 : Forces 13 101 13 [1,8,0,3,11,0,4,6,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step377119 : Forces 13 101 14 [1,8,0,3,11,0,4,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step438513 : Forces 13 101 16 [1,8,13,3,11,0,4,6,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step438514 : Forces 13 101 16 [1,8,13,3,11,15,4,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step438515 : Forces 13 101 16 [1,8,13,3,11,0,4,6,15,12,5,2] [] Required := by
  refine collision 2 5 8 10 27 ?_
  decide +kernel

theorem step418257 : Forces 13 101 15 [1,8,13,3,11,0,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step438513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438514⟩, True.intro⟩, True.intro⟩, step438515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377120 : Forces 13 101 14 [1,8,13,3,11,0,4,6,0,12,5,2] [] Required := by
  refine advance 3 5 ?_ step418257
  decide +kernel

theorem step377121 : Forces 13 101 14 [1,8,0,3,11,13,4,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step377122 : Forces 13 101 14 [1,8,0,3,11,0,4,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step303520 : Forces 13 101 13 [1,8,0,3,11,0,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step377119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377120⟩, True.intro⟩, True.intro⟩, step377121⟩, True.intro⟩, True.intro⟩, step377122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210944 : Forces 13 101 12 [1,8,0,3,11,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step303516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303517⟩, True.intro⟩, True.intro⟩, step303518⟩, True.intro⟩, True.intro⟩, step303519⟩, step303520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303521 : Forces 13 101 13 [1,8,0,3,0,11,4,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303522 : Forces 13 101 13 [1,8,12,3,0,11,4,6,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step303523 : Forces 13 101 13 [1,8,0,3,12,11,4,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step377123 : Forces 13 101 14 [1,8,0,3,0,11,4,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377124 : Forces 13 101 14 [1,8,13,3,0,11,4,6,12,0,5,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step377125 : Forces 13 101 14 [1,8,0,3,13,11,4,6,12,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step377126 : Forces 13 101 14 [1,8,0,3,0,11,4,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step303524 : Forces 13 101 13 [1,8,0,3,0,11,4,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step377123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377124⟩, True.intro⟩, step377125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377127 : Forces 13 101 14 [1,8,0,3,0,11,4,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377128 : Forces 13 101 14 [1,8,13,3,0,11,4,6,0,12,5,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step418258 : Forces 13 101 15 [1,8,0,3,13,11,4,6,0,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418259 : Forces 13 101 15 [1,8,14,3,13,11,4,6,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418260 : Forces 13 101 15 [1,8,0,3,13,11,4,6,14,12,5,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step377129 : Forces 13 101 14 [1,8,0,3,13,11,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step418258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377130 : Forces 13 101 14 [1,8,0,3,0,11,4,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step303525 : Forces 13 101 13 [1,8,0,3,0,11,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step377127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377128⟩, True.intro⟩, step377129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210945 : Forces 13 101 12 [1,8,0,3,0,11,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step303521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303522⟩, True.intro⟩, step303523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303524⟩, step303525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303526 : Forces 13 101 13 [1,8,0,3,0,0,4,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step303527 : Forces 13 101 13 [1,8,12,3,0,0,4,6,11,0,5,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step303528 : Forces 13 101 13 [1,8,0,3,12,0,4,6,11,0,5,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step377131 : Forces 13 101 14 [1,8,0,3,0,12,4,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377132 : Forces 13 101 14 [1,8,13,3,0,12,4,6,11,0,5,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step377133 : Forces 13 101 14 [1,8,0,3,13,12,4,6,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377134 : Forces 13 101 14 [1,8,0,3,0,12,4,6,11,13,5,2] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step303529 : Forces 13 101 13 [1,8,0,3,0,12,4,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step377131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377132⟩, True.intro⟩, step377133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303530 : Forces 13 101 13 [1,8,0,3,0,0,4,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step210946 : Forces 13 101 12 [1,8,0,3,0,0,4,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step303526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303527⟩, True.intro⟩, step303528⟩, step303529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303531 : Forces 13 101 13 [1,8,0,3,0,0,4,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303532 : Forces 13 101 13 [1,8,12,3,0,0,4,6,0,11,5,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step377135 : Forces 13 101 14 [1,8,0,3,12,0,4,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377136 : Forces 13 101 14 [1,8,13,3,12,0,4,6,0,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step418261 : Forces 13 101 15 [1,8,0,3,12,13,4,6,0,11,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418262 : Forces 13 101 15 [1,8,14,3,12,13,4,6,0,11,5,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step418263 : Forces 13 101 15 [1,8,0,3,12,13,4,6,14,11,5,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step377137 : Forces 13 101 14 [1,8,0,3,12,13,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step418261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377138 : Forces 13 101 14 [1,8,0,3,12,0,4,6,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step303533 : Forces 13 101 13 [1,8,0,3,12,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step377135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377136⟩, True.intro⟩, True.intro⟩, step377137⟩, True.intro⟩, True.intro⟩, step377138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303534 : Forces 13 101 13 [1,8,0,3,0,12,4,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step303535 : Forces 13 101 13 [1,8,0,3,0,0,4,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step210947 : Forces 13 101 12 [1,8,0,3,0,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step303531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303532⟩, True.intro⟩, step303533⟩, step303534⟩, True.intro⟩, True.intro⟩, step303535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134624 : Forces 13 101 11 [1,8,0,3,0,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step210942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210943⟩, True.intro⟩, step210944⟩, step210945⟩, True.intro⟩, True.intro⟩, step210946⟩, step210947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74781 : Forces 13 101 10 [1,8,0,3,0,0,4,6,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step134624
  decide +kernel

theorem step35050 : Forces 13 101 9 [1,8,0,3,0,0,4,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74781
  decide +kernel

theorem step35051 : Forces 13 101 9 [1,0,8,3,0,0,4,6,0,0,5,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c9a241481ca3162882),(1087,p 0x32a92940949c89a294814a3122082),(435,p 0xa528318c)] ?_
  decide +kernel

theorem step35052 : Forces 13 101 9 [1,0,0,3,8,0,4,6,0,0,5,2] [] Required := by
  refine priced 10004 [(619,p 0x32c98940c49c99062883106962882),(103,p 0x32c94940949c89062883106962882),(309,p 0x32a92940949c88e62873105962882),(618,p 0x294a0a1082)] ?_
  decide +kernel

theorem step74782 : Forces 13 101 10 [1,0,0,3,0,8,4,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step74783 : Forces 13 101 10 [1,9,0,3,0,8,4,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step74784 : Forces 13 101 10 [1,0,9,3,0,8,4,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74785 : Forces 13 101 10 [1,0,0,3,9,8,4,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step74786 : Forces 13 101 10 [1,0,0,3,0,8,4,6,9,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74787 : Forces 13 101 10 [1,0,0,3,0,8,4,6,0,9,5,2] [] Required := by
  refine priced 9998 [(612,p 0xc98940c49c524c4482907962882),(204,p 0x4a5234529048a1082),(1225,p 0x12948529448a1082),(204,p 0x529448a1082)] ?_
  decide +kernel

theorem step35053 : Forces 13 101 9 [1,0,0,3,0,8,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step74782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74783⟩, step74784⟩, True.intro⟩, step74785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74786⟩, step74787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35054 : Forces 13 101 9 [1,0,0,3,0,0,4,6,8,0,5,2] [] Required := by
  refine priced 10002 [(606,p 0x326292314818a3954c82907962882),(152,p 0x326292314818a3933c72905962882),(75,p 0xc94a4932c52904922082),(758,p 0x48a1082)] ?_
  decide +kernel

theorem step35055 : Forces 13 101 9 [1,0,0,3,0,0,4,6,0,8,5,2] [] Required := by
  refine priced 50 [(3,p 0x1931281893934482906962882),(1,p 0x1525281293912c52904922082),(5,p 0x12948f2c529048a1082),(2,p 0x4a523c529448a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step15647 : Forces 13 101 8 [1,0,0,3,0,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step35049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35050⟩, step35051⟩, True.intro⟩, step35052⟩, step35053⟩, True.intro⟩, True.intro⟩, step35054⟩, step35055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7202 : Forces 13 101 7 [1,0,0,3,0,0,4,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15647
  decide +kernel

theorem step35056 : Forces 13 101 9 [1,0,0,3,0,0,4,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step134625 : Forces 13 101 11 [1,8,0,3,0,0,4,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210948 : Forces 13 101 12 [1,8,10,3,0,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step210949 : Forces 13 101 12 [1,8,10,3,11,0,4,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step210950 : Forces 13 101 12 [1,8,10,3,0,11,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x3262924c941c4a0c3c72902946),(455,p 0x193149264a0e21061e3148),(454,p 0x192949264a0e21061a2948)] ?_
  decide +kernel

theorem step210951 : Forces 13 101 12 [1,8,10,3,0,0,4,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step210952 : Forces 13 101 12 [1,8,10,3,0,0,4,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step134626 : Forces 13 101 11 [1,8,10,3,0,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step210948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210949⟩, step210950⟩, True.intro⟩, step210951⟩, True.intro⟩, step210952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210953 : Forces 13 101 12 [1,8,0,3,10,0,4,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210954 : Forces 13 101 12 [1,8,11,3,10,0,4,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step210955 : Forces 13 101 12 [1,8,0,3,10,11,4,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step210956 : Forces 13 101 12 [1,8,0,3,10,0,4,11,6,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step210957 : Forces 13 101 12 [1,8,0,3,10,0,4,0,6,11,5,2] [] Required := by
  refine priced 9997 [(185,p 0x32620e4c8314418834518828c2),(185,p 0x32520e4c731439882c518828c2),(926,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step134627 : Forces 13 101 11 [1,8,0,3,10,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step210953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210954⟩, True.intro⟩, True.intro⟩, step210955⟩, True.intro⟩, step210956⟩, True.intro⟩, step210957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134628 : Forces 13 101 11 [1,8,0,3,0,10,4,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step210958 : Forces 13 101 12 [1,8,0,3,0,0,4,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210959 : Forces 13 101 12 [1,8,11,3,0,0,4,10,6,0,5,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step210960 : Forces 13 101 12 [1,8,0,3,11,0,4,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step210961 : Forces 13 101 12 [1,8,0,3,0,11,4,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step210962 : Forces 13 101 12 [1,8,0,3,0,0,4,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step134629 : Forces 13 101 11 [1,8,0,3,0,0,4,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step210958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210959⟩, True.intro⟩, step210960⟩, step210961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134630 : Forces 13 101 11 [1,8,0,3,0,0,4,0,6,10,5,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c99e39482c418820c2),(476,p 0x54941c89e39482c418820c2),(477,p 0x54941c79e39482c418820c2)] ?_
  decide +kernel

theorem step74788 : Forces 13 101 10 [1,8,0,3,0,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step134625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134626⟩, True.intro⟩, step134627⟩, step134628⟩, True.intro⟩, step134629⟩, True.intro⟩, step134630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35057 : Forces 13 101 9 [1,8,0,3,0,0,4,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74788
  decide +kernel

theorem step35058 : Forces 13 101 9 [1,0,8,3,0,0,4,0,6,0,5,2] [] Required := by
  refine priced 10002 [(312,p 0x32629264a41c9a239481ca3162882),(313,p 0x3262924c941c99e314814a3122082),(625,p 0x3262924c941c89e294814a3122082),(313,p 0x3252924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step35059 : Forces 13 101 9 [1,0,0,3,8,0,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x32629264c41c99062883107962882),(285,p 0x32629264b41c99062883106962882),(572,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step35060 : Forces 13 101 9 [1,0,0,3,0,8,4,0,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step35061 : Forces 13 101 9 [1,0,0,3,0,0,4,8,6,0,5,2] [] Required := by
  refine priced 5002 [(249,p 0x326292314818a3934c82907962882),(149,p 0x326292314818a3933c72905962882),(25,p 0x3262922d4814a3933c72905922082),(373,p 0x631848a1082)] ?_
  decide +kernel

theorem step35062 : Forces 13 101 9 [1,0,0,3,0,0,4,0,6,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15648 : Forces 13 101 8 [1,0,0,3,0,0,4,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step35056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35057⟩, step35058⟩, True.intro⟩, step35059⟩, step35060⟩, True.intro⟩, step35061⟩, True.intro⟩, step35062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7203 : Forces 13 101 7 [1,0,0,3,0,0,4,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15648
  decide +kernel

theorem step35063 : Forces 13 101 9 [1,0,0,3,0,0,4,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step134631 : Forces 13 101 11 [1,8,0,3,0,0,4,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134632 : Forces 13 101 11 [1,8,10,3,0,0,4,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step134633 : Forces 13 101 11 [1,8,0,3,10,0,4,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303536 : Forces 13 101 13 [1,8,0,3,0,10,4,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303537 : Forces 13 101 13 [1,8,12,3,0,10,4,0,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xca6420e21061a3148),(1,p 0xba2420e21061a3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step303538 : Forces 13 101 13 [1,8,0,3,12,10,4,0,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x194c941c420c2c418820c2),(769,p 0x194c841c420c24418820c2),(1539,p 0x9a2420e)] ?_
  decide +kernel

theorem step303539 : Forces 13 101 13 [1,8,0,3,0,10,4,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step303540 : Forces 13 101 13 [1,8,0,3,0,10,4,0,12,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210963 : Forces 13 101 12 [1,8,0,3,0,10,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step303536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303537⟩, True.intro⟩, step303538⟩, True.intro⟩, True.intro⟩, step303539⟩, step303540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134634 : Forces 13 101 11 [1,8,0,3,0,10,4,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210963
  decide +kernel

theorem step303541 : Forces 13 101 13 [1,8,0,3,0,0,4,10,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303542 : Forces 13 101 13 [1,8,12,3,0,0,4,10,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step303543 : Forces 13 101 13 [1,8,0,3,12,0,4,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step303544 : Forces 13 101 13 [1,8,0,3,0,12,4,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step303545 : Forces 13 101 13 [1,8,0,3,0,0,4,10,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step210964 : Forces 13 101 12 [1,8,0,3,0,0,4,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step303541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303542⟩, True.intro⟩, step303543⟩, step303544⟩, True.intro⟩, True.intro⟩, step303545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134635 : Forces 13 101 11 [1,8,0,3,0,0,4,10,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210964
  decide +kernel

theorem step134636 : Forces 13 101 11 [1,8,0,3,0,0,4,0,10,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529020c6)] ?_
  decide +kernel

theorem step74789 : Forces 13 101 10 [1,8,0,3,0,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134632⟩, True.intro⟩, step134633⟩, step134634⟩, True.intro⟩, step134635⟩, step134636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35064 : Forces 13 101 9 [1,8,0,3,0,0,4,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step74789
  decide +kernel

theorem step35065 : Forces 13 101 9 [1,0,8,3,0,0,4,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35066 : Forces 13 101 9 [1,0,0,3,8,0,4,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step74790 : Forces 13 101 10 [1,0,0,3,0,8,4,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step418264 : Forces 13 101 15 [1,9,0,3,0,8,4,0,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step418265 : Forces 13 101 15 [1,9,14,3,0,8,4,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step418266 : Forces 13 101 15 [1,9,0,3,14,8,4,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step438516 : Forces 13 101 16 [1,9,0,3,0,8,4,14,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step438517 : Forces 13 101 16 [1,9,15,3,0,8,4,14,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438518 : Forces 13 101 16 [1,9,0,3,15,8,4,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step438519 : Forces 13 101 16 [1,9,0,3,0,8,4,14,15,6,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step418267 : Forces 13 101 15 [1,9,0,3,0,8,4,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step438516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438517⟩, True.intro⟩, step438518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418268 : Forces 13 101 15 [1,9,0,3,0,8,4,0,14,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step377139 : Forces 13 101 14 [1,9,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step418264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418265⟩, True.intro⟩, step418266⟩, True.intro⟩, True.intro⟩, step418267⟩, step418268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303546 : Forces 13 101 13 [1,9,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step377139
  decide +kernel

theorem step210965 : Forces 13 101 12 [1,9,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step303546
  decide +kernel

theorem step134637 : Forces 13 101 11 [1,9,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step210965
  decide +kernel

theorem step74791 : Forces 13 101 10 [1,9,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step134637
  decide +kernel

theorem step74792 : Forces 13 101 10 [1,0,9,3,0,8,4,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74793 : Forces 13 101 10 [1,0,0,3,9,8,4,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step74794 : Forces 13 101 10 [1,0,0,3,0,8,4,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step74795 : Forces 13 101 10 [1,0,0,3,0,8,4,0,9,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3c72904922082)] ?_
  decide +kernel

theorem step35067 : Forces 13 101 9 [1,0,0,3,0,8,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step74790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74791⟩, step74792⟩, True.intro⟩, step74793⟩, True.intro⟩, True.intro⟩, step74794⟩, step74795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35068 : Forces 13 101 9 [1,0,0,3,0,0,4,8,0,6,5,2] [] Required := by
  refine priced 50 [(3,p 0x1931281893934482906962882),(1,p 0x1525281293912c52904922082),(5,p 0x12948f2c529048a1082),(2,p 0x4a523c529448a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35069 : Forces 13 101 9 [1,0,0,3,0,0,4,0,8,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15649 : Forces 13 101 8 [1,0,0,3,0,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step35063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35064⟩, step35065⟩, True.intro⟩, step35066⟩, step35067⟩, True.intro⟩, step35068⟩, step35069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7204 : Forces 13 101 7 [1,0,0,3,0,0,4,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15649
  decide +kernel

theorem step2878 : Forces 13 101 6 [1,0,0,3,0,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7198⟩, step7199⟩, True.intro⟩, step7200⟩, step7201⟩, True.intro⟩, step7202⟩, step7203⟩, step7204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2879 : Forces 13 101 6 [1,0,0,3,0,0,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d34472905962882),(1,p 0x32cb24a504d13c62904922082),(1,p 0x32ca64a5044f34529038e1882)] ?_
  decide +kernel

end Pure13L101
