import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21584 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21585 : Forces 13 101 9 [1,2,8,4,0,0,7,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21586 : Forces 13 101 9 [1,2,0,4,8,0,7,0,0,0,6,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(556,p 0x32caa4a0e44831439882c518828c2),(185,p 0x32caa4a0e44731439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step49061 : Forces 13 101 10 [1,2,0,4,0,8,7,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step49062 : Forces 13 101 10 [1,2,9,4,0,8,7,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49063 : Forces 13 101 10 [1,2,0,4,9,8,7,0,0,0,6,5] [] Required := by
  refine priced 10004 [(455,p 0x19659290712830841442082c518828c2),(227,p 0x65954941c420c2c518820c2),(227,p 0x65954941c420c24418820c2),(455,p 0x6574c841c420c24418820c2)] ?_
  decide +kernel

theorem step99762 : Forces 13 101 11 [1,2,0,4,0,8,7,9,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99763 : Forces 13 101 11 [1,2,10,4,0,8,7,9,0,0,6,5] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step99764 : Forces 13 101 11 [1,2,0,4,10,8,7,9,0,0,6,5] [] Required := by
  refine priced 28 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step99765 : Forces 13 101 11 [1,2,0,4,0,8,7,9,10,0,6,5] [] Required := by
  refine priced 10002 [(476,p 0x64c5245a9029472239482c518828c2),(476,p 0x32629229481e394824418820c2),(477,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step99766 : Forces 13 101 11 [1,2,0,4,0,8,7,9,0,10,6,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step49064 : Forces 13 101 10 [1,2,0,4,0,8,7,9,0,0,6,5] [] Required := by
  refine splitGap ?_ step99762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99763⟩, True.intro⟩, step99764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99765⟩, step99766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49065 : Forces 13 101 10 [1,2,0,4,0,8,7,0,9,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49066 : Forces 13 101 10 [1,2,0,4,0,8,7,0,0,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step21587 : Forces 13 101 9 [1,2,0,4,0,8,7,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49062⟩, True.intro⟩, step49063⟩, True.intro⟩, True.intro⟩, step49064⟩, step49065⟩, step49066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49067 : Forces 13 101 10 [1,2,0,4,0,0,7,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step49068 : Forces 13 101 10 [1,2,9,4,0,0,7,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49069 : Forces 13 101 10 [1,2,0,4,9,0,7,8,0,0,6,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step99767 : Forces 13 101 11 [1,2,0,4,0,9,7,8,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99768 : Forces 13 101 11 [1,2,10,4,0,9,7,8,0,0,6,5] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step99769 : Forces 13 101 11 [1,2,0,4,10,9,7,8,0,0,6,5] [] Required := by
  refine priced 28 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step99770 : Forces 13 101 11 [1,2,0,4,0,9,7,8,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step99771 : Forces 13 101 11 [1,2,0,4,0,9,7,8,0,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step49070 : Forces 13 101 10 [1,2,0,4,0,9,7,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step99767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99768⟩, True.intro⟩, step99769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99770⟩, step99771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49071 : Forces 13 101 10 [1,2,0,4,0,0,7,8,9,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2)] ?_
  decide +kernel

theorem step49072 : Forces 13 101 10 [1,2,0,4,0,0,7,8,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step21588 : Forces 13 101 9 [1,2,0,4,0,0,7,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49068⟩, True.intro⟩, step49069⟩, step49070⟩, True.intro⟩, True.intro⟩, step49071⟩, step49072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21589 : Forces 13 101 9 [1,2,0,4,0,0,7,0,8,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step49073 : Forces 13 101 10 [1,2,0,4,0,0,7,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49074 : Forces 13 101 10 [1,2,9,4,0,0,7,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49075 : Forces 13 101 10 [1,2,0,4,9,0,7,0,0,8,6,5] [] Required := by
  refine priced 51 [(3,p 0xcae520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518828c2),(1,p 0xcaa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step99772 : Forces 13 101 11 [1,2,0,4,0,9,7,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99773 : Forces 13 101 11 [1,2,10,4,0,9,7,0,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99774 : Forces 13 101 11 [1,2,0,4,10,9,7,0,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253079 : Forces 13 101 13 [1,2,0,4,0,9,7,10,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253080 : Forces 13 101 13 [1,2,12,4,0,9,7,10,0,8,6,5] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step253081 : Forces 13 101 13 [1,2,0,4,12,9,7,10,0,8,6,5] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step253082 : Forces 13 101 13 [1,2,0,4,0,9,7,10,12,8,6,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step165703 : Forces 13 101 12 [1,2,0,4,0,9,7,10,0,8,6,5] [] Required := by
  refine splitGap ?_ step253079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253080⟩, True.intro⟩, step253081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99775 : Forces 13 101 11 [1,2,0,4,0,9,7,10,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165703
  decide +kernel

theorem step99776 : Forces 13 101 11 [1,2,0,4,0,9,7,0,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49076 : Forces 13 101 10 [1,2,0,4,0,9,7,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step99772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99773⟩, True.intro⟩, step99774⟩, True.intro⟩, True.intro⟩, step99775⟩, step99776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99777 : Forces 13 101 11 [1,2,0,4,0,0,7,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99778 : Forces 13 101 11 [1,2,10,4,0,0,7,9,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99779 : Forces 13 101 11 [1,2,0,4,10,0,7,9,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step253083 : Forces 13 101 13 [1,2,0,4,0,10,7,9,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253084 : Forces 13 101 13 [1,2,12,4,0,10,7,9,0,8,6,5] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step253085 : Forces 13 101 13 [1,2,0,4,12,10,7,9,0,8,6,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step253086 : Forces 13 101 13 [1,2,0,4,0,10,7,9,12,8,6,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step165704 : Forces 13 101 12 [1,2,0,4,0,10,7,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step253083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253084⟩, True.intro⟩, step253085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99780 : Forces 13 101 11 [1,2,0,4,0,10,7,9,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165704
  decide +kernel

theorem step99781 : Forces 13 101 11 [1,2,0,4,0,0,7,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49077 : Forces 13 101 10 [1,2,0,4,0,0,7,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step99777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99778⟩, True.intro⟩, step99779⟩, step99780⟩, True.intro⟩, True.intro⟩, step99781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49078 : Forces 13 101 10 [1,2,0,4,0,0,7,0,9,8,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21590 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49074⟩, True.intro⟩, step49075⟩, step49076⟩, True.intro⟩, step49077⟩, step49078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10161 : Forces 13 101 8 [1,2,0,4,0,0,7,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step21584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21585⟩, True.intro⟩, step21586⟩, step21587⟩, True.intro⟩, step21588⟩, step21589⟩, step21590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21591 : Forces 13 101 9 [1,2,0,4,0,0,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step21592 : Forces 13 101 9 [1,2,8,4,0,0,0,7,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21593 : Forces 13 101 9 [1,2,0,4,8,0,0,7,0,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32c9894134c8314418834518828c2),(541,p 0x32c9894134c831439882c518828c2),(270,p 0x32c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step49079 : Forces 13 101 10 [1,2,0,4,0,8,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49080 : Forces 13 101 10 [1,2,9,4,0,8,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49081 : Forces 13 101 10 [1,2,0,4,9,8,0,7,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step99782 : Forces 13 101 11 [1,2,0,4,0,8,9,7,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99783 : Forces 13 101 11 [1,2,10,4,0,8,9,7,0,0,6,5] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step99784 : Forces 13 101 11 [1,2,0,4,10,8,9,7,0,0,6,5] [] Required := by
  refine priced 28 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step99785 : Forces 13 101 11 [1,2,0,4,0,8,9,7,10,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step99786 : Forces 13 101 11 [1,2,0,4,0,8,9,7,0,10,6,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step49082 : Forces 13 101 10 [1,2,0,4,0,8,9,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step99782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99783⟩, True.intro⟩, step99784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99785⟩, step99786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49083 : Forces 13 101 10 [1,2,0,4,0,8,0,7,9,0,6,5] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step99787 : Forces 13 101 11 [1,2,0,4,0,8,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99788 : Forces 13 101 11 [1,2,10,4,0,8,0,7,0,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step99789 : Forces 13 101 11 [1,2,0,4,10,8,0,7,0,9,6,5] [] Required := by
  refine priced 21 [(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step253087 : Forces 13 101 13 [1,2,0,4,0,8,10,7,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253088 : Forces 13 101 13 [1,2,12,4,0,8,10,7,0,9,6,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253089 : Forces 13 101 13 [1,2,0,4,12,8,10,7,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step253090 : Forces 13 101 13 [1,2,0,4,0,8,10,7,12,9,6,5] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step165705 : Forces 13 101 12 [1,2,0,4,0,8,10,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step253087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253088⟩, True.intro⟩, step253089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99790 : Forces 13 101 11 [1,2,0,4,0,8,10,7,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165705
  decide +kernel

theorem step99791 : Forces 13 101 11 [1,2,0,4,0,8,0,7,10,9,6,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step49084 : Forces 13 101 10 [1,2,0,4,0,8,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step99787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99788⟩, True.intro⟩, step99789⟩, True.intro⟩, step99790⟩, True.intro⟩, step99791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21594 : Forces 13 101 9 [1,2,0,4,0,8,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49080⟩, True.intro⟩, step49081⟩, True.intro⟩, step49082⟩, True.intro⟩, step49083⟩, step49084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49085 : Forces 13 101 10 [1,2,0,4,0,0,8,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step49086 : Forces 13 101 10 [1,2,9,4,0,0,8,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49087 : Forces 13 101 10 [1,2,0,4,9,0,8,7,0,0,6,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step99792 : Forces 13 101 11 [1,2,0,4,0,9,8,7,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99793 : Forces 13 101 11 [1,2,10,4,0,9,8,7,0,0,6,5] [] Required := by
  refine collision 0 4 5 7 17 ?_
  decide +kernel

theorem step99794 : Forces 13 101 11 [1,2,0,4,10,9,8,7,0,0,6,5] [] Required := by
  refine priced 28 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step99795 : Forces 13 101 11 [1,2,0,4,0,9,8,7,10,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step253091 : Forces 13 101 13 [1,2,0,4,0,9,8,7,0,10,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253092 : Forces 13 101 13 [1,2,12,4,0,9,8,7,0,10,6,5] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step253093 : Forces 13 101 13 [1,2,0,4,12,9,8,7,0,10,6,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step253094 : Forces 13 101 13 [1,2,0,4,0,9,8,7,12,10,6,5] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step165706 : Forces 13 101 12 [1,2,0,4,0,9,8,7,0,10,6,5] [] Required := by
  refine splitGap ?_ step253091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253092⟩, True.intro⟩, step253093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99796 : Forces 13 101 11 [1,2,0,4,0,9,8,7,0,10,6,5] [] Required := by
  refine advance 10 12 ?_ step165706
  decide +kernel

theorem step49088 : Forces 13 101 10 [1,2,0,4,0,9,8,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step99792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99793⟩, True.intro⟩, step99794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99795⟩, step99796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49089 : Forces 13 101 10 [1,2,0,4,0,0,8,7,9,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2)] ?_
  decide +kernel

theorem step49090 : Forces 13 101 10 [1,2,0,4,0,0,8,7,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step21595 : Forces 13 101 9 [1,2,0,4,0,0,8,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step49085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49086⟩, True.intro⟩, step49087⟩, step49088⟩, True.intro⟩, True.intro⟩, step49089⟩, step49090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21596 : Forces 13 101 9 [1,2,0,4,0,0,0,7,8,0,6,5] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step49091 : Forces 13 101 10 [1,2,0,4,0,0,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49092 : Forces 13 101 10 [1,2,9,4,0,0,0,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49093 : Forces 13 101 10 [1,2,0,4,9,0,0,7,0,8,6,5] [] Required := by
  refine priced 10003 [(208,p 0xc9894154c8314418834618830c2),(209,p 0xc9894154c831441882c518828c2),(208,p 0xc98941544831441882c518828c2),(208,p 0xc98941344831439882c518828c2),(209,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step99797 : Forces 13 101 11 [1,2,0,4,0,9,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99798 : Forces 13 101 11 [1,2,10,4,0,9,0,7,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99799 : Forces 13 101 11 [1,2,0,4,10,9,0,7,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step99800 : Forces 13 101 11 [1,2,0,4,0,9,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99801 : Forces 13 101 11 [1,2,0,4,0,9,0,7,10,8,6,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step49094 : Forces 13 101 10 [1,2,0,4,0,9,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step99797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99798⟩, True.intro⟩, step99799⟩, True.intro⟩, step99800⟩, True.intro⟩, step99801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99802 : Forces 13 101 11 [1,2,0,4,0,0,9,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99803 : Forces 13 101 11 [1,2,10,4,0,0,9,7,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99804 : Forces 13 101 11 [1,2,0,4,10,0,9,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99805 : Forces 13 101 11 [1,2,0,4,0,10,9,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99806 : Forces 13 101 11 [1,2,0,4,0,0,9,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49095 : Forces 13 101 10 [1,2,0,4,0,0,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step99802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99803⟩, True.intro⟩, step99804⟩, step99805⟩, True.intro⟩, True.intro⟩, step99806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49096 : Forces 13 101 10 [1,2,0,4,0,0,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step21597 : Forces 13 101 9 [1,2,0,4,0,0,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step49091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49092⟩, True.intro⟩, step49093⟩, step49094⟩, step49095⟩, True.intro⟩, step49096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10162 : Forces 13 101 8 [1,2,0,4,0,0,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step21591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21592⟩, True.intro⟩, step21593⟩, step21594⟩, step21595⟩, True.intro⟩, step21596⟩, step21597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10163 : Forces 13 101 8 [1,2,0,4,0,0,0,0,7,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step21598 : Forces 13 101 9 [1,2,0,4,0,0,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step21599 : Forces 13 101 9 [1,2,8,4,0,0,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21600 : Forces 13 101 9 [1,2,0,4,8,0,0,0,0,7,6,5] [] Required := by
  refine priced 16 [(1,p 0x195d344731439882c518828c2),(1,p 0x195d344731439882c418820c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step49097 : Forces 13 101 10 [1,2,0,4,0,8,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49098 : Forces 13 101 10 [1,2,9,4,0,8,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49099 : Forces 13 101 10 [1,2,0,4,9,8,0,0,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99807 : Forces 13 101 11 [1,2,0,4,0,8,9,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99808 : Forces 13 101 11 [1,2,10,4,0,8,9,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99809 : Forces 13 101 11 [1,2,0,4,10,8,9,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step253095 : Forces 13 101 13 [1,2,0,4,0,8,9,10,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253096 : Forces 13 101 13 [1,2,12,4,0,8,9,10,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step403920 : Forces 13 101 15 [1,2,0,4,12,8,9,10,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403921 : Forces 13 101 15 [1,2,14,4,12,8,9,10,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step403922 : Forces 13 101 15 [1,2,0,4,12,8,9,10,14,7,6,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step349038 : Forces 13 101 14 [1,2,0,4,12,8,9,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step403920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253097 : Forces 13 101 13 [1,2,0,4,12,8,9,10,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349038
  decide +kernel

theorem step253098 : Forces 13 101 13 [1,2,0,4,0,8,9,10,12,7,6,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step165707 : Forces 13 101 12 [1,2,0,4,0,8,9,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step253095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253096⟩, True.intro⟩, step253097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99810 : Forces 13 101 11 [1,2,0,4,0,8,9,10,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165707
  decide +kernel

theorem step99811 : Forces 13 101 11 [1,2,0,4,0,8,9,0,10,7,6,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step49100 : Forces 13 101 10 [1,2,0,4,0,8,9,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step99807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99808⟩, True.intro⟩, step99809⟩, True.intro⟩, True.intro⟩, step99810⟩, step99811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99812 : Forces 13 101 11 [1,2,0,4,0,8,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99813 : Forces 13 101 11 [1,2,10,4,0,8,0,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99814 : Forces 13 101 11 [1,2,0,4,10,8,0,9,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step99815 : Forces 13 101 11 [1,2,0,4,0,8,10,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99816 : Forces 13 101 11 [1,2,0,4,0,8,0,9,10,7,6,5] [] Required := by
  refine priced 10002 [(278,p 0x1324e622394824418820c2),(1389,p 0x1120e61e314824418820c2),(277,p 0xf1ce61a3148)] ?_
  decide +kernel

theorem step49101 : Forces 13 101 10 [1,2,0,4,0,8,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step99812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99813⟩, True.intro⟩, step99814⟩, True.intro⟩, step99815⟩, True.intro⟩, step99816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49102 : Forces 13 101 10 [1,2,0,4,0,8,0,0,9,7,6,5] [] Required := by
  refine priced 10004 [(455,p 0x65524e622394834518828c2),(681,p 0x55320e61e394824418820c2),(228,p 0x5511ce61a314824418820c2)] ?_
  decide +kernel

theorem step21601 : Forces 13 101 9 [1,2,0,4,0,8,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49098⟩, True.intro⟩, step49099⟩, True.intro⟩, step49100⟩, step49101⟩, step49102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49103 : Forces 13 101 10 [1,2,0,4,0,0,8,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49104 : Forces 13 101 10 [1,2,9,4,0,0,8,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49105 : Forces 13 101 10 [1,2,0,4,9,0,8,0,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99817 : Forces 13 101 11 [1,2,0,4,0,9,8,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99818 : Forces 13 101 11 [1,2,10,4,0,9,8,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step253099 : Forces 13 101 13 [1,2,0,4,10,9,8,0,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step253100 : Forces 13 101 13 [1,2,12,4,10,9,8,0,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step432145 : Forces 13 101 16 [1,2,0,4,10,9,8,12,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432146 : Forces 13 101 16 [1,2,15,4,10,9,8,12,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432147 : Forces 13 101 16 [1,2,0,4,10,9,8,12,15,7,6,5] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step403923 : Forces 13 101 15 [1,2,0,4,10,9,8,12,0,7,6,5] [] Required := by
  refine splitGap ?_ step432145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349039 : Forces 13 101 14 [1,2,0,4,10,9,8,12,0,7,6,5] [] Required := by
  refine advance 3 5 ?_ step403923
  decide +kernel

theorem step253101 : Forces 13 101 13 [1,2,0,4,10,9,8,12,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349039
  decide +kernel

theorem step253102 : Forces 13 101 13 [1,2,0,4,10,9,8,0,12,7,6,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step165708 : Forces 13 101 12 [1,2,0,4,10,9,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step253099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253101⟩, step253102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99819 : Forces 13 101 11 [1,2,0,4,10,9,8,0,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165708
  decide +kernel

theorem step99820 : Forces 13 101 11 [1,2,0,4,0,9,8,10,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99821 : Forces 13 101 11 [1,2,0,4,0,9,8,0,10,7,6,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step49106 : Forces 13 101 10 [1,2,0,4,0,9,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step99817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99818⟩, True.intro⟩, step99819⟩, True.intro⟩, True.intro⟩, step99820⟩, step99821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99822 : Forces 13 101 11 [1,2,0,4,0,0,8,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99823 : Forces 13 101 11 [1,2,10,4,0,0,8,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99824 : Forces 13 101 11 [1,2,0,4,10,0,8,9,0,7,6,5] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step99825 : Forces 13 101 11 [1,2,0,4,0,10,8,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99826 : Forces 13 101 11 [1,2,0,4,0,0,8,9,10,7,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step49107 : Forces 13 101 10 [1,2,0,4,0,0,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step99822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99823⟩, True.intro⟩, step99824⟩, step99825⟩, True.intro⟩, True.intro⟩, step99826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49108 : Forces 13 101 10 [1,2,0,4,0,0,8,0,9,7,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21602 : Forces 13 101 9 [1,2,0,4,0,0,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49104⟩, True.intro⟩, step49105⟩, step49106⟩, True.intro⟩, step49107⟩, step49108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49109 : Forces 13 101 10 [1,2,0,4,0,0,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49110 : Forces 13 101 10 [1,2,9,4,0,0,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49111 : Forces 13 101 10 [1,2,0,4,9,0,0,8,0,7,6,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99827 : Forces 13 101 11 [1,2,0,4,0,9,0,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99828 : Forces 13 101 11 [1,2,10,4,0,9,0,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99829 : Forces 13 101 11 [1,2,0,4,10,9,0,8,0,7,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step99830 : Forces 13 101 11 [1,2,0,4,0,9,10,8,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99831 : Forces 13 101 11 [1,2,0,4,0,9,0,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49112 : Forces 13 101 10 [1,2,0,4,0,9,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step99827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99828⟩, True.intro⟩, step99829⟩, True.intro⟩, step99830⟩, True.intro⟩, step99831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99832 : Forces 13 101 11 [1,2,0,4,0,0,9,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99833 : Forces 13 101 11 [1,2,10,4,0,0,9,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99834 : Forces 13 101 11 [1,2,0,4,10,0,9,8,0,7,6,5] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step253103 : Forces 13 101 13 [1,2,0,4,0,10,9,8,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253104 : Forces 13 101 13 [1,2,12,4,0,10,9,8,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step403924 : Forces 13 101 15 [1,2,0,4,12,10,9,8,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403925 : Forces 13 101 15 [1,2,14,4,12,10,9,8,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step403926 : Forces 13 101 15 [1,2,0,4,12,10,9,8,14,7,6,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step349040 : Forces 13 101 14 [1,2,0,4,12,10,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step403924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253105 : Forces 13 101 13 [1,2,0,4,12,10,9,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349040
  decide +kernel

theorem step253106 : Forces 13 101 13 [1,2,0,4,0,10,9,8,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step165709 : Forces 13 101 12 [1,2,0,4,0,10,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step253103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253104⟩, True.intro⟩, step253105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99835 : Forces 13 101 11 [1,2,0,4,0,10,9,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165709
  decide +kernel

theorem step99836 : Forces 13 101 11 [1,2,0,4,0,0,9,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49113 : Forces 13 101 10 [1,2,0,4,0,0,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step99832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99833⟩, True.intro⟩, step99834⟩, step99835⟩, True.intro⟩, True.intro⟩, step99836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49114 : Forces 13 101 10 [1,2,0,4,0,0,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step21603 : Forces 13 101 9 [1,2,0,4,0,0,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step49109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49110⟩, True.intro⟩, step49111⟩, step49112⟩, step49113⟩, True.intro⟩, step49114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21604 : Forces 13 101 9 [1,2,0,4,0,0,0,0,8,7,6,5] [] Required := by
  refine priced 9999 [(667,p 0xcaa89e39482c518828c2),(666,p 0xaa689e394824418820c2)] ?_
  decide +kernel

theorem step10164 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step21598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21599⟩, True.intro⟩, step21600⟩, step21601⟩, step21602⟩, step21603⟩, step21604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1432 : Forces 13 101 6 [1,2,0,0,4,0,0,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca6990628f2c518828c2),(1,p 0xcb2cb29a688e628d24418820c2),(1,p 0xcb2ca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1433 : Forces 13 101 6 [1,2,5,0,4,0,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595d54c831478c41862083102),(385,p 0x65965955344731468a41852082902),(384,p 0x6596574d344731458841842082102),(289,p 0x6596554d144731458841842082102),(384,p 0x6596554d13c631458841842082102),(1026,p 0xcb2aa699e318c),(353,p 0xcaeaa689e318c),(96,p 0x18c60a52889e318c),(352,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step1434 : Forces 13 101 6 [1,2,0,5,4,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(270,p 0x6596596574c831441883c618830c2),(361,p 0x6596596534c831439882c518828c2),(270,p 0x65965965344831439882c518828c2),(90,p 0x6596594d344731439882c518828c2),(180,p 0x1965925291e318c),(30,p 0x1964c52839ce),(180,p 0x1964a52839ce)] ?_
  decide +kernel

theorem step1435 : Forces 13 101 6 [1,2,0,0,4,5,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(64,p 0x65965965524e612729134618830c2),(191,p 0x65965965524e612728f34618830c2),(95,p 0x65965965524e612728f34518828c2),(64,p 0x65965965324e612728f34518828c2),(191,p 0x65965965324e610728d34518828c2),(32,p 0x6596594d11ce60e728d1c318818c2),(924,p 0x6596554d11ce60e728d1c318818c2),(31,p 0x6596554cf1ce60e728d1c318818c2),(160,p 0xcb2aa642101c318818c2),(31,p 0x1964a5284210)] ?_
  decide +kernel

theorem step1436 : Forces 13 101 6 [1,2,0,0,4,0,5,0,0,0,0,0] [] Required := by
  refine priced 10000 [(727,p 0x6596595ca41c990628f2c518828c2),(182,p 0x6596594c941c890628d2c518828c2),(485,p 0x6596554c841c78e628b1c318818c2),(61,p 0x6596534c841c78c628b1c318818c2),(60,p 0x6595494a4318c1c318818c2),(182,p 0xcae5294),(1333,p 0x325ad6)] ?_
  decide +kernel

theorem step1437 : Forces 13 101 6 [1,2,0,0,4,0,0,5,0,0,0,0] [] Required := by
  refine priced 99 [(3,p 0x65965931282e992629134618830c2),(1,p 0x65965931282a992628d2c518828c2),(4,p 0x6596592d282a890628d2c518828c2),(6,p 0x65965325282278c628b1c318818c2),(2,p 0x195ca528318c),(10,p 0x325ad6)] ?_
  decide +kernel

theorem step1438 : Forces 13 101 6 [1,2,0,0,4,0,0,0,5,0,0,0] [] Required := by
  refine priced 10003 [(431,p 0x65964c524cae992628f34618830c2),(250,p 0x65964c524baa990628f2c518828c2),(138,p 0x65964c524aa678e628b2c518828c2),(389,p 0x65964b5249a278e628b1c318818c2),(14,p 0x6595cb5249a278c62891c318818c2),(42,p 0x1964a52839ce1c318818c2)] ?_
  decide +kernel

theorem step1439 : Forces 13 101 6 [1,2,0,0,4,0,0,0,0,5,0,0] [] Required := by
  refine priced 9999 [(563,p 0x659316a32caa890628f34518828c2),(188,p 0x659316a32caa890628f2c518828c2),(47,p 0x659316a2e9a278e628d1c318818c2),(610,p 0x659316a2a9a278e628b1c318818c2),(47,p 0x659316a2a8a278e628b1c318818c2),(141,p 0x659316a2a8a268c628b1c318818c2),(47,p 0x659316a2a89e68c628b1c318818c2),(94,p 0xcb262d444f3463142108),(117,p 0x6318)] ?_
  decide +kernel

end Pure13L101
